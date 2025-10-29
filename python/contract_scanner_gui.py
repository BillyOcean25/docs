import requests
import json
from datetime import date, timedelta, datetime
import math
import smtplib
from email.mime.text import MIMEText
from email.mime.multipart import MIMEMultipart
from email.mime.application import MIMEApplication
import sqlite3
import logging
import csv
from bs4 import BeautifulSoup
import tkinter as tk
from tkinter import messagebox, scrolledtext, ttk
import time
import os

# Adjustable variables for wide net (up to 7)
API_KEY = "SAM-7a682ef2-ab93-410f-bb0d-23e11d6dd6af"  # Replace with your SAM.gov API key
EMAIL_FROM = "austin@tailwindsolutionsllc.com"
EMAIL_TO = "austin@tailwindsolutionsllc.com"
EMAIL_PASSWORD = "your_email_password"  # Replace with your Gmail app password
KEYWORDS = [
    "disaster restoration",
    "emergency recovery",
    "facility remediation",
    "water damage",
    "mold remediation",
]
SET_ASIDE = "SDVOSBC"
NAICS = "562910"  # Default, user can change via GUI
PTYPE = "k,o,p"  # Includes presolicitation
MIN_VALUE = 50000  # Minimum contract value
MIN_RELEVANCE = 0.20  # Minimum relevance threshold
CENTER_LAT = 36.1627  # Nashville, TN
CENTER_LON = -86.7816
RADIUS_MI = 3000.00  # US-wide radius
API_DELAY = 2.0  # Increased delay to avoid rate limits
DB_FILE = "opportunities.db"
LOG_FILE = "scans.log"
CSV_FILE = "opportunities.csv"

SET_ASIDE_OPTIONS = [
    ("All Set-Asides", ""),
    ("Unrestricted", "NONE"),
    ("Total Small Business", "SB"),
    ("Small Disadvantaged Business", "SDB"),
    ("8(a) Competed", "8A"),
    ("8(a) Sole Source", "8AN"),
    ("HUBZone", "HUB"),
    ("Service-Disabled Veteran-Owned", "SDVOSBC"),
    ("Veteran-Owned Small Business", "VSA"),
    ("Women-Owned Small Business", "WOSB"),
    ("Economically Disadvantaged WOSB", "EDWOSB"),
    ("Alaska Native Corporation", "ANC"),
    ("Indian Small Business Economic Enterprise", "ISBEE"),
    ("Joint Venture", "JV"),
]
SET_ASIDE_DISPLAY_TO_CODE = {display: code for display, code in SET_ASIDE_OPTIONS}
SET_ASIDE_CODE_TO_DISPLAY = {code: display for display, code in SET_ASIDE_OPTIONS}

# Guidance for difficult state sources (403 = authentication required, 404 = moved page, etc.)
STATE_FEED_HINTS = {
    "AZ": "The Arizona Procurement Portal blocks anonymous traffic. Sign in and export opportunities manually or use an official feed.",
    "CT": "CTSource reorganised its pages. Confirm the current bid board URL from https://portal.ct.gov/DAS/CTSource before scraping.",
    "GA": "Georgia's procurement site drops connections without a browser session. Manual review is usually required.",
    "ID": "Idaho recently moved their bid listings. Update the URL after verifying the latest location on purchasing.idaho.gov.",
    "IN": "Indiana's procurement pages redirect through JavaScript. Capture opportunities via the Indiana Supplier Portal instead.",
    "KY": "Kentucky's eProcurement portal requires vendor credentials. Log in and download reports from within the portal.",
    "ME": "Maine's procurement listings relocated under the DAFS Procurement Services site; update the URL accordingly.",
    "MI": "Michigan DTMB procurement blocks unauthenticated scrapers. Use SIGMA VSS with credentials to access data.",
    "MN": "Minnesota's OSP site is now part of mn.gov supplier portal. Confirm the current RSS or download link manually.",
    "NH": "New Hampshire purchasing pages require a valid session cookie. Manual download is recommended.",
    "NJ": "New Jersey's business portal enforces WAF checks. Use the state's bid extraction tools after logging in.",
    "ND": "North Dakota moved procurement resources to nd.gov/omb/vendor. Update to their published solicitation list URL.",
    "OH": "Ohio's procure site switched to myohio.gov authentication. Retrieve opportunities via their supplier portal.",
    "SC": "South Carolina's procurement listings moved into the SCEIS supplier portal. Log in to export active bids.",
    "TN": "Tennessee CPO requires a TLS handshake with modern ciphers; running behind a corporate network or browser often succeeds.",
    "VT": "Vermont's BGS portal enforces Cloudflare browser checks. Use manual downloads after passing verification.",
    "WA": "Washington DES site renders bids client-side. Use their open data feed or manually export from DES Contracts.",
    "WV": "West Virginia's wvoasis portal is account restricted. Sign in and use the Oasis reporting features.",
}

# Logging setup
logging.basicConfig(filename=LOG_FILE, level=logging.INFO, format='%(asctime)s - %(message)s')

# SQLite setup
conn = sqlite3.connect(DB_FILE)
c = conn.cursor()
c.execute(
    '''CREATE TABLE IF NOT EXISTS opportunities 
             (notice_id TEXT PRIMARY KEY, date TEXT, data TEXT, due_date TEXT, value REAL, relevance REAL, distance REAL, source TEXT, sole_source INTEGER, naics_valid INTEGER)'''
)
conn.commit()


# Haversine formula
def haversine(lat1, lon1, lat2, lon2):
    R = 3958.8  # Earth radius in miles
    dlat = math.radians(lat2 - lat1)
    dlon = math.radians(lon2 - lon1)
    a = math.sin(dlat / 2) ** 2 + math.cos(math.radians(lat1)) * math.cos(math.radians(lat2)) * math.sin(dlon / 2) ** 2
    c = 2 * math.atan2(math.sqrt(a), math.sqrt(1 - a))
    return R * c


# Get lat/lon from ZIP
def get_lat_lon_from_zip(zip_code):
    url = f"https://nominatim.openstreetmap.org/search?postalcode={zip_code}&country=USA&format=json&limit=1"
    headers = {'User-Agent': 'ContractScanner/1.0'}
    try:
        response = requests.get(url, headers=headers)
        data = response.json()
        if data:
            return float(data[0]['lat']), float(data[0]['lon'])
        return None, None
    except Exception:
        return None, None


def _active_keywords():
    return [kw for kw in KEYWORDS if kw]


# Preserve ordering when deduplicating warning messages
def _unique_ordered(items):
    seen = set()
    unique = []
    for item in items:
        if item not in seen:
            unique.append(item)
            seen.add(item)
    return unique


# Calculate relevance
def calculate_relevance(text):
    keywords = _active_keywords()
    if not keywords:
        return 1.0
    text_lower = text.lower()
    matched = sum(1 for keyword in keywords if keyword in text_lower)
    return matched / len(keywords)


# Helper for keyword filtering
def matches_keywords(text):
    keywords = _active_keywords()
    if not keywords:
        return True
    text_lower = text.lower()
    return any(keyword in text_lower for keyword in keywords)


# Parse due date
def parse_due_date(date_str):
    if not date_str:
        return None
    formats = ["%Y-%m-%d", "%m/%d/%Y", "%Y-%m-%dT%H:%M:%S", "%m-%d-%Y"]
    for fmt in formats:
        try:
            return datetime.strptime(date_str[:19], fmt)
        except Exception:
            continue
    return None


# Check sole-source
def is_sole_source(opp):
    if opp.get("solicitationType") == "SS" or "sole source" in opp.get("title", "").lower():
        return 1
    return 0


# Validate NAICS (simulated officer)
def is_naics_valid(opp):
    naics_codes = opp.get("naicsCode", "").split(',')
    return 1 if NAICS in naics_codes else 0


# Search federal with rate limit and retries
def _parse_sam_error(response):
    try:
        data = response.json()
    except ValueError:
        return response.text.strip()
    return data.get("error", {}).get("message") or json.dumps(data)


def search_federal_opportunities(days_back=1, progress_callback=None):
    warnings = []
    if not API_KEY.strip() or "YOUR_SAM_API_KEY" in API_KEY:
        message = "Skipping SAM.gov search: add a valid API key in the GUI and try again."
        logging.warning(message)
        warnings.append(message)
        return [], _unique_ordered(warnings)
    posted_from = (date.today() - timedelta(days=days_back)).strftime("%m/%d/%Y")
    posted_to = date.today().strftime("%m/%d/%Y")
    url = "https://api.sam.gov/opportunities/v2/search"
    params = {
        "api_key": API_KEY,
        "postedFrom": posted_from,
        "postedTo": posted_to,
        "limit": 1000,
        "ptype": PTYPE,
        "ncode": NAICS,
    }
    if SET_ASIDE:
        params["typeOfSetAside"] = SET_ASIDE
    response = None
    for attempt in range(3):  # Retry up to 3 times
        try:
            response = requests.get(url, params=params, timeout=60)
            if response.status_code in (401, 403):
                message = _parse_sam_error(response) or response.reason
                detailed = f"SAM.gov search blocked ({response.status_code}): {message}"
                logging.error(detailed)
                hint = "Update your SAM.gov API key or confirm the account has Opportunity API access."
                if message and "api key" in message.lower():
                    hint = (
                        "SAM.gov reports the API key as invalid. Generate a fresh key at https://sam.gov/content/api-keys "
                        "and paste it into the GUI before rerunning."
                    )
                warnings.append(f"{detailed} {hint}")
                return [], _unique_ordered(warnings)
            response.raise_for_status()  # Raise if not 200 OK
            break
        except Exception as e:
            logging.error(f"Federal search attempt {attempt+1} failed: {str(e)}")
            time.sleep(API_DELAY * (2 ** attempt))  # Exponential backoff
            if attempt == 2:
                warnings.append(f"SAM.gov search failed after retries: {e}")
                return [], _unique_ordered(warnings)
    if response is None:
        warnings.append("SAM.gov search did not return a response.")
        return [], _unique_ordered(warnings)
    data = response.json()
    opportunities = data.get("opportunitiesData", [])
    new_matches = []
    session = requests.Session()  # Persistent session for better connection handling
    for i, opp in enumerate(opportunities):
        if progress_callback and opportunities:
            progress_callback(i / len(opportunities) * 100)
        title = opp.get("title", "").lower()
        if not matches_keywords(title):
            continue
        notice_id = opp.get("noticeId")
        desc_url = f"https://api.sam.gov/prod/opportunities/v1/noticedesc?noticeid={notice_id}&api_key={API_KEY}"
        for attempt in range(3):  # Retry for description
            try:
                desc_response = session.get(desc_url)
                desc_response.raise_for_status()
                desc = desc_response.text.lower()
                break
            except Exception as e:
                logging.error(f"Description fetch attempt {attempt+1} failed for {notice_id}: {str(e)}")
                time.sleep(API_DELAY * (2 ** attempt))
                if attempt == 2:
                    desc = ""
        full_text = title + " " + desc
        relevance = calculate_relevance(full_text)
        if relevance < MIN_RELEVANCE:
            continue
        value_str = opp.get("baseAndAllOptionsValue", {}).get("description", "0").replace("$", "").replace(",", "")
        value = float(value_str) if value_str.replace(".", "").isdigit() else 0
        if value < MIN_VALUE and value > 0:
            continue
        due_date_str = opp.get("responseDate")
        due_date = parse_due_date(due_date_str)
        if due_date and due_date < datetime.now():
            continue
        c.execute("SELECT notice_id FROM opportunities WHERE notice_id = ?", (notice_id,))
        if c.fetchone():
            continue
        distance = float('inf')
        pop = opp.get("placeOfPerformance", {})
        zip_code = pop.get("zip")
        if zip_code:
            lat, lon = get_lat_lon_from_zip(zip_code)
            if lat and lon:
                distance = haversine(CENTER_LAT, CENTER_LON, lat, lon)
        sole_source = is_sole_source(opp)
        naics_valid = is_naics_valid(opp)
        opp['relevance'] = relevance
        opp['distance'] = distance
        opp['value'] = value
        opp['due_date'] = due_date_str
        opp['source'] = 'federal'
        opp['sole_source'] = sole_source
        opp['naics_valid'] = naics_valid
        c.execute(
            "INSERT INTO opportunities (notice_id, date, data, due_date, value, relevance, distance, source, sole_source, naics_valid) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?)",
            (
                notice_id,
                date.today().isoformat(),
                json.dumps(opp),
                due_date_str,
                value,
                relevance,
                distance,
                'federal',
                sole_source,
                naics_valid,
            ),
        )
        conn.commit()
        new_matches.append(opp)
        time.sleep(API_DELAY)  # Rate limit handling
    return new_matches, _unique_ordered(warnings)


# State URLs (all states; prioritized parsing for TN/TX/FL)
STATE_URLS = {
    'AL': 'https://alabamabuys.gov/page.aspx/en/buy/homepage',
    'AK': 'https://aws.state.ak.us/OnlinePublicNotices/',
    'AZ': 'https://app.az.gov/',
    'AR': 'https://arbuy.arkansas.gov/bso/',
    'CA': 'https://caleprocure.ca.gov/',
    'CO': 'https://www.bidscolorado.com/',
    'CT': 'https://portal.ct.gov/DAS/CTSource/Bid-Board',
    'DE': 'https://mmp.delaware.gov/Bids/',
    'FL': 'https://vendor.myfloridamarketplace.com/',
    'GA': 'http://doas.ga.gov/state-purchasing/supplier-services',
    'HI': 'https://hands.ehawaii.gov/hands/opportunities',
    'ID': 'https://purchasing.idaho.gov/bid-opportunities/',
    'IL': 'https://www2.illinois.gov/cpo/procurement/Pages/BidBuy.aspx',
    'IN': 'https://www.in.gov/idoa/procurement/current-opportunities/',
    'IA': 'https://bidopportunities.iowa.gov/',
    'KS': 'https://admin.ks.gov/offices/procurement-and-contracts',
    'KY': 'https://finance.ky.gov/eProcurement/Pages/default.aspx',
    'LA': 'https://wwwcfprd.doa.louisiana.gov/osp/lapac/pubMain.cfm',
    'ME': 'https://www.maine.gov/procurement/bids/',
    'MD': 'https://procurement.maryland.gov/',
    'MA': 'https://www.commbuys.com/bso/',
    'MI': 'https://www.michigan.gov/dtmb/procurement/bid-opportunities',
    'MN': 'https://mn.gov/admin/osp/bidding-and-contracts/',
    'MS': 'https://www.ms.gov/dfa/contract_bid_search/Home/Sell',
    'MO': 'https://missouribuys.mo.gov/',
    'MT': 'https://bids.mt.gov/',
    'NE': 'https://das.nebraska.gov/materiel/purchasing.html',
    'NV': 'https://purchasing.nv.gov/Bids/',
    'NH': 'https://www.das.nh.gov/purchasing/vendors.aspx',
    'NJ': 'https://www.nj.gov/njbusiness/contracting/',
    'NM': 'https://www.generalservices.state.nm.us/state-purchasing/',
    'NY': 'https://ogs.ny.gov/procurement',
    'NC': 'https://ncadmin.nc.gov/divisions/purchase-contract',
    'ND': 'https://www.nd.gov/omb/agency/state-procurement-office',
    'OH': 'https://procure.ohio.gov/',
    'OK': 'https://oklahoma.gov/omes/divisions/central-purchasing/suppliers-and-payees/supplier-portal.html',
    'OR': 'https://oregonbuys.oregon.gov/',
    'PA': 'https://www.dgs.pa.gov/Bidding-and-Procurement/Pages/default.aspx',
    'RI': 'https://purchasing.ri.gov/',
    'SC': 'https://procurement.sc.gov/vendor/contract-opps',
    'SD': 'https://boa.sd.gov/state-procurement/bids-rfps/',
    'TN': 'https://www.tn.gov/generalservices/procurement/central-procurement-office--cpo-/supplier-information/invitations-to-bid--itb-.html',
    'TX': 'https://comptroller.texas.gov/purchasing/',
    'UT': 'https://statecontracts.utah.gov/',
    'VT': 'https://bgs.vermont.gov/purchasing-contracting',
    'VA': 'https://eva.virginia.gov/',
    'WA': 'https://des.wa.gov/services/contracting-purchasing',
    'WV': 'https://wvoasis.gov/Purchasing/BidOpportunities',
    'WI': 'https://vendornet.wi.gov/',
    'WY': 'https://ai.wyo.gov/divisions/general-services/purchasing/bid-opportunities',
}


# Search state with rate limit and retries
def search_state_opportunities(progress_callback=None):
    all_matches = []
    warnings = []
    session = requests.Session()
    session.headers.update({
        "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
        "(KHTML, like Gecko) Chrome/120.0 Safari/537.36"
    })
    for i, (state, url) in enumerate(STATE_URLS.items()):
        if progress_callback:
            progress_callback(i / len(STATE_URLS) * 50)  # 50% for state
        response = None
        error_message = None
        for attempt in range(3):
            try:
                response = session.get(url, timeout=60)
                response.raise_for_status()
                break
            except Exception as e:
                logging.error(f"State {state} attempt {attempt+1} failed: {str(e)}")
                time.sleep(API_DELAY * (2 ** attempt))
                if attempt == 2:
                    error_message = str(e)
        if response is None or response.status_code >= 400:
            reason = error_message
            if not reason and response is not None:
                reason = response.reason
            if not reason:
                reason = "no response"
            hint = STATE_FEED_HINTS.get(state)
            message = f"Skipped {state} feed: {reason}"
            if hint:
                message = f"{message}. Hint: {hint}"
            warnings.append(message)
            continue
        soup = BeautifulSoup(response.text, 'html.parser')
        if state in ['TN', 'TX', 'FL']:
            if state == 'TN':
                table = soup.find('table')
                if not table:
                    continue
                rows = table.find_all('tr')[1:]
                for row in rows:
                    cols = row.find_all('td')
                    if len(cols) < 3:
                        continue
                    event_num = cols[0].text.strip()
                    title = cols[1].text.strip()
                    if not matches_keywords(title):
                        continue
                    end_date = cols[2].text.strip()
                    relevance = calculate_relevance(title)
                    if relevance < MIN_RELEVANCE:
                        continue
                    due_date = parse_due_date(end_date)
                    if due_date and due_date < datetime.now():
                        continue
                    c.execute("SELECT notice_id FROM opportunities WHERE notice_id = ?", (event_num,))
                    if c.fetchone():
                        continue
                    value = MIN_VALUE if MIN_VALUE > 0 else 100000
                    distance = 0
                    opp = {
                        "state": state,
                        "event_num": event_num,
                        "title": title,
                        "due_date": end_date,
                        "value": value,
                        "relevance": relevance,
                        "distance": distance,
                        "source": "state",
                        "sole_source": 0,
                        "naics_valid": 1,
                    }
                    c.execute(
                        "INSERT INTO opportunities (notice_id, date, data, due_date, value, relevance, distance, source, sole_source, naics_valid) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?)",
                        (
                            event_num,
                            date.today().isoformat(),
                            json.dumps(opp),
                            end_date,
                            value,
                            relevance,
                            distance,
                            'state',
                            0,
                            1,
                        ),
                    )
                    conn.commit()
                    all_matches.append(opp)
            else:
                links = soup.find_all('a', href=True, text=lambda t: t and matches_keywords(t))
                for link in links:
                    event_num = link.get('href').split('/')[-1]
                    title = link.text.strip()
                    relevance = calculate_relevance(title)
                    if relevance < MIN_RELEVANCE:
                        continue
                    c.execute("SELECT notice_id FROM opportunities WHERE notice_id = ?", (event_num,))
                    if c.fetchone():
                        continue
                    value = MIN_VALUE if MIN_VALUE > 0 else 100000
                    opp = {
                        "state": state,
                        "event_num": event_num,
                        "title": title,
                        "due_date": "N/A",
                        "value": value,
                        "relevance": relevance,
                        "distance": 0,
                        "source": "state",
                        "sole_source": 0,
                        "naics_valid": 1,
                    }
                    c.execute(
                        "INSERT INTO opportunities (notice_id, date, data, due_date, value, relevance, distance, source, sole_source, naics_valid) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?)",
                        (
                            event_num,
                            date.today().isoformat(),
                            json.dumps(opp),
                            "N/A",
                            value,
                            relevance,
                            0,
                            'state',
                            0,
                            1,
                        ),
                    )
                    conn.commit()
                    all_matches.append(opp)
        else:
            links = soup.find_all('a', href=True, text=lambda t: t and matches_keywords(t))
            for link in links:
                event_num = link.get('href').split('/')[-1]
                title = link.text.strip()
                relevance = calculate_relevance(title)
                if relevance < MIN_RELEVANCE:
                    continue
                c.execute("SELECT notice_id FROM opportunities WHERE notice_id = ?", (event_num,))
                if c.fetchone():
                    continue
                value = MIN_VALUE if MIN_VALUE > 0 else 100000
                opp = {
                    "state": state,
                    "event_num": event_num,
                    "title": title,
                    "due_date": "N/A",
                    "value": value,
                    "relevance": relevance,
                    "distance": 0,
                    "source": "state",
                    "sole_source": 0,
                    "naics_valid": 1,
                }
                c.execute(
                    "INSERT INTO opportunities (notice_id, date, data, due_date, value, relevance, distance, source, sole_source, naics_valid) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?)",
                    (
                        event_num,
                        date.today().isoformat(),
                        json.dumps(opp),
                        "N/A",
                        value,
                        relevance,
                        0,
                        'state',
                        0,
                        1,
                    ),
                )
                conn.commit()
                all_matches.append(opp)
        time.sleep(API_DELAY)  # Rate limit handling
    if progress_callback:
        progress_callback(50 + ((i + 1) / len(STATE_URLS) * 50))  # Corrected for increasing progress
    return all_matches, _unique_ordered(warnings)


# Export DB to CSV (high-relevance only)
def export_to_csv(matches):
    if not matches:
        if os.path.exists(CSV_FILE):
            os.remove(CSV_FILE)
        logging.info("No matches to export; removed existing CSV if present.")
        return None

    headers = [
        'notice_id',
        'title',
        'source',
        'state',
        'value',
        'relevance',
        'distance_mi',
        'distance_km',
        'due_date',
        'sole_source',
        'naics_valid',
        'set_aside',
    ]

    with open(CSV_FILE, 'w', newline='') as f:
        writer = csv.writer(f)
        writer.writerow(headers)
        for opp in matches:
            notice_id = opp.get('noticeId') or opp.get('event_num') or opp.get('id')
            distance_mi = opp.get('distance')
            distance_km = distance_mi * 1.60934 if isinstance(distance_mi, (int, float)) else ''
            writer.writerow([
                notice_id,
                opp.get('title', ''),
                opp.get('source', ''),
                opp.get('state', ''),
                f"{opp.get('value', 0):.2f}" if isinstance(opp.get('value'), (int, float)) else opp.get('value', ''),
                f"{opp.get('relevance', 0):.2f}",
                f"{distance_mi:.2f}" if isinstance(distance_mi, (int, float)) and not math.isinf(distance_mi) else '',
                f"{distance_km:.2f}" if isinstance(distance_km, (int, float)) and not math.isinf(distance_mi) else '',
                opp.get('due_date', ''),
                opp.get('sole_source', ''),
                opp.get('naics_valid', ''),
                SET_ASIDE,
            ])

    logging.info("Exported matches to CSV for email attachment.")
    return CSV_FILE


# Weekly report
def weekly_report():
    week_ago = (date.today() - timedelta(days=7)).isoformat()
    c.execute(
        "SELECT source, COUNT(*) as count, AVG(value) as avg_value, AVG(relevance) as avg_relevance, SUM(sole_source) as sole_count, SUM(value) as total_value FROM opportunities WHERE date >= ? GROUP BY source",
        (week_ago,),
    )
    rows = c.fetchall()
    report = "Weekly Summary:\n"
    for row in rows:
        report += f"{row[0]}: {row[1]} opps, Avg Value: ${row[2]:.2f}, Total Value: ${row[5]:.2f}, Avg Relevance: {row[3]:.2f}, Sole-Source: {row[4]}\n"
    return report


# Send alert with CSV attachment
def send_alert(matches_federal, matches_state, attachment_path=None):
    all_matches = matches_federal + matches_state
    if not all_matches:
        return
    all_matches.sort(key=lambda x: (-x['relevance'], -x['value'], x['distance'], -x.get('sole_source', 0)))
    msg = MIMEMultipart()
    msg['From'] = EMAIL_FROM
    msg['To'] = EMAIL_TO
    msg['Subject'] = "Daily Prioritized Contract Opportunities"
    body = weekly_report() + "\nNew Federal Opportunities:\n"
    for opp in [m for m in all_matches if m['source'] == 'federal']:
        sole = "(Sole Source)" if opp.get('sole_source', 0) else ""
        naics = "(NAICS Valid)" if opp.get('naics_valid', 0) else ""
        body += (
            f"- {opp.get('title', '')} {sole} {naics} (ID: {opp.get('noticeId', '')}, Value: ${opp.get('value', 0):.2f}, "
            f"Relevance: {opp.get('relevance', 0):.2f}, Distance: {opp.get('distance', 0):.2f}mi "
            f"({opp.get('distance', 0) * 1.60934:.2f}km), Due: {opp.get('due_date', '')})\n"
        )
    body += "\nNew State Opportunities:\n"
    for opp in [m for m in all_matches if m['source'] == 'state']:
        body += (
            f"- {opp.get('title', '')} (State: {opp.get('state', '')}, ID: {opp.get('event_num', '')}, Value: ${opp.get('value', 0):.2f}, "
            f"Relevance: {opp.get('relevance', 0):.2f}, Due: {opp.get('due_date', '')})\n"
        )
    msg.attach(MIMEText(body, 'plain'))

    if attachment_path and os.path.exists(attachment_path):
        with open(attachment_path, 'rb') as f:
            csv_part = MIMEApplication(f.read(), Name=os.path.basename(attachment_path))
            csv_part['Content-Disposition'] = f'attachment; filename="{os.path.basename(attachment_path)}"'
            msg.attach(csv_part)
    try:
        server = smtplib.SMTP('smtp.gmail.com', 587)
        server.starttls()
        server.login(EMAIL_FROM, EMAIL_PASSWORD)
        server.sendmail(EMAIL_FROM, EMAIL_TO, msg.as_string())
        server.quit()
        logging.info("Alert with CSV sent.")
    except Exception as e:
        logging.error(f"Email error: {str(e)}")


# Main scan function with progress
def run_scan(estimate_monthly=False, progress_callback=None):
    warnings = []
    if estimate_monthly:
        federal, fed_warnings = search_federal_opportunities(days_back=30, progress_callback=progress_callback)
        state, state_warnings = search_state_opportunities(progress_callback=progress_callback)
        msg = f"Estimated monthly federal: {len(federal)}, state: {len(state)}"
    else:
        federal, fed_warnings = search_federal_opportunities(days_back=1, progress_callback=progress_callback)
        state, state_warnings = search_state_opportunities(progress_callback=progress_callback)
        msg = f"Found {len(federal)} new federal, {len(state)} new state."
    warnings.extend(fed_warnings)
    warnings.extend(state_warnings)
    warnings = _unique_ordered(warnings)
    logging.info(msg)
    csv_path = export_to_csv(federal + state)
    send_alert(federal, state, attachment_path=csv_path)
    return msg, warnings


def _run_scan_with_ui(start_message, success_message, estimate_monthly=False):
    progress_bar['value'] = 0
    output_text.delete(1.0, tk.END)
    output_text.insert(tk.END, start_message + "\n")
    output_text.see(tk.END)
    try:
        def update_progress(value):
            progress_bar['value'] = value
            root.update_idletasks()

        msg, warnings = run_scan(estimate_monthly=estimate_monthly, progress_callback=update_progress)
        output_text.insert(tk.END, msg + "\n")
        if warnings:
            output_text.insert(tk.END, "Warnings:\n" + "\n".join(warnings) + "\n")
        output_text.see(tk.END)
        detail_message = msg + "\nCheck your email for alerts and scans.log for details."
        if warnings:
            detail_message += "\n\nWarnings:\n" + "\n".join(warnings)
        messagebox.showinfo(success_message, detail_message)
    except Exception as e:
        output_text.insert(tk.END, f"Error: {str(e)}\n")
        output_text.see(tk.END)
        messagebox.showerror("Error", str(e))


# GUI Functions
def update_variables():
    global MIN_VALUE, MIN_RELEVANCE, RADIUS_MI, CENTER_LAT, CENTER_LON, API_DELAY, NAICS, KEYWORDS, SET_ASIDE, API_KEY
    try:
        MIN_VALUE = float(min_value_entry.get())
        MIN_RELEVANCE = float(min_relevance_entry.get())
        RADIUS_MI = float(radius_entry.get())
        CENTER_LAT = float(center_lat_entry.get())
        CENTER_LON = float(center_lon_entry.get())
        API_DELAY = float(api_delay_entry.get())
        NAICS = naics_entry.get().strip()
        API_KEY = api_key_entry.get().strip()
        keywords_raw = keywords_entry.get()
        KEYWORDS = [kw.strip().lower() for kw in keywords_raw.split(',') if kw.strip()]
        selected_display = set_aside_var.get()
        SET_ASIDE = SET_ASIDE_DISPLAY_TO_CODE.get(selected_display, "")
        messagebox.showinfo("Update", "Variables updated successfully!")
    except ValueError:
        messagebox.showerror("Error", "Please enter valid numbers for variables.")


def run_daily_scan():
    _run_scan_with_ui("Starting daily scan...", "Scan Complete", estimate_monthly=False)


def run_monthly_estimate():
    _run_scan_with_ui("Starting monthly estimate...", "Estimate Complete", estimate_monthly=True)


def run_full_search():
    _run_scan_with_ui("Starting full search across all sources...", "Search Complete", estimate_monthly=False)


def view_log():
    try:
        with open(LOG_FILE, 'r') as f:
            log_content = f.read()
        log_window = tk.Toplevel(root)
        log_window.title("Scan Log")
        log_window.configure(bg="black")
        text = scrolledtext.ScrolledText(log_window, wrap=tk.WORD, width=80, height=20, bg="black", fg="green")
        text.insert(tk.INSERT, log_content)
        text.pack()
    except Exception as e:
        messagebox.showerror("Error", str(e))


def view_db():
    try:
        c.execute("SELECT * FROM opportunities")
        rows = c.fetchall()
        db_content = "\n".join([str(row) for row in rows])
        db_window = tk.Toplevel(root)
        db_window.title("Database Entries")
        db_window.configure(bg="black")
        text = scrolledtext.ScrolledText(db_window, wrap=tk.WORD, width=80, height=20, bg="black", fg="green")
        text.insert(tk.INSERT, db_content if rows else "No entries yet.")
        text.pack()
    except Exception as e:
        messagebox.showerror("Error", str(e))


def clear_db():
    if messagebox.askyesno("Confirm", "Are you sure you want to clear the database?"):
        c.execute("DELETE FROM opportunities")
        conn.commit()
        messagebox.showinfo("Success", "Database cleared.")


def clear_log():
    if messagebox.askyesno("Confirm", "Are you sure you want to clear the log?"):
        with open(LOG_FILE, 'w') as f:
            f.write("")
        messagebox.showinfo("Success", "Log cleared.")


# GUI Setup
root = tk.Tk()
root.title("Contract Scanner GUI")
root.geometry("500x650")
root.configure(bg="black")

tk.Label(root, text="Government Contract Scanner", font=("Arial", 16, "bold"), bg="black", fg="green").pack(pady=10)

# Variable inputs
tk.Label(root, text="Adjustable Variables:", bg="black", fg="orange").pack()
tk.Label(root, text="Min Value ($):", bg="black", fg="orange").pack()
min_value_entry = tk.Entry(root)
min_value_entry.insert(0, MIN_VALUE)
min_value_entry.pack()
tk.Label(root, text="Min Relevance:", bg="black", fg="orange").pack()
min_relevance_entry = tk.Entry(root)
min_relevance_entry.insert(0, MIN_RELEVANCE)
min_relevance_entry.pack()
tk.Label(root, text="Radius (miles):", bg="black", fg="orange").pack()
radius_entry = tk.Entry(root)
radius_entry.insert(0, RADIUS_MI)
radius_entry.pack()
tk.Label(root, text="Center Lat:", bg="black", fg="orange").pack()
center_lat_entry = tk.Entry(root)
center_lat_entry.insert(0, CENTER_LAT)
center_lat_entry.pack()
tk.Label(root, text="Center Lon:", bg="black", fg="orange").pack()
center_lon_entry = tk.Entry(root)
center_lon_entry.insert(0, CENTER_LON)
center_lon_entry.pack()
tk.Label(root, text="API Delay (seconds):", bg="black", fg="orange").pack()
api_delay_entry = tk.Entry(root)
api_delay_entry.insert(0, API_DELAY)
api_delay_entry.pack()
tk.Label(root, text="NAICS Code:", bg="black", fg="orange").pack()
naics_entry = tk.Entry(root)
naics_entry.insert(0, NAICS)
naics_entry.pack()

tk.Label(root, text="SAM.gov API Key:", bg="black", fg="orange").pack()
api_key_entry = tk.Entry(root, show="*")
api_key_entry.insert(0, API_KEY)
api_key_entry.pack()

tk.Label(root, text="Keywords (comma-separated):", bg="black", fg="orange").pack()
keywords_entry = tk.Entry(root)
keywords_entry.insert(0, ", ".join(KEYWORDS))
keywords_entry.pack()

tk.Label(root, text="Set-Aside Category:", bg="black", fg="orange").pack()
set_aside_var = tk.StringVar(value=SET_ASIDE_CODE_TO_DISPLAY.get(SET_ASIDE, "All Set-Asides"))
set_aside_combo = ttk.Combobox(root, textvariable=set_aside_var, values=list(SET_ASIDE_DISPLAY_TO_CODE.keys()), state="readonly")
set_aside_combo.pack()

tk.Button(root, text="Update Variables", command=update_variables, width=20, height=2, bg="green", fg="black", font=("Arial", 12)).pack(pady=5)

# Buttons
tk.Button(root, text="Run Full Search", command=run_full_search, width=20, height=2, bg="green", fg="black", font=("Arial", 12)).pack(pady=5)
tk.Button(root, text="Run Daily Scan", command=run_daily_scan, width=20, height=2, bg="green", fg="black", font=("Arial", 12)).pack(pady=5)
tk.Button(root, text="Estimate Monthly Opportunities", command=run_monthly_estimate, width=20, height=2, bg="green", fg="black", font=("Arial", 12)).pack(pady=5)
tk.Button(root, text="View Log", command=view_log, width=20, height=2, bg="orange", fg="black", font=("Arial", 12)).pack(pady=5)
tk.Button(root, text="View Database", command=view_db, width=20, height=2, bg="orange", fg="black", font=("Arial", 12)).pack(pady=5)
tk.Button(root, text="Clear Database", command=clear_db, width=20, height=2, bg="orange", fg="black", font=("Arial", 12)).pack(pady=5)
tk.Button(root, text="Clear Log", command=clear_log, width=20, height=2, bg="orange", fg="black", font=("Arial", 12)).pack(pady=5)

# Progress Bar
progress_bar = ttk.Progressbar(root, length=300, mode='determinate', maximum=100)
progress_bar.pack(pady=5)

# Output Text
output_text = scrolledtext.ScrolledText(root, wrap=tk.WORD, width=50, height=10, bg="black", fg="green")
output_text.pack(pady=5)

root.mainloop()
conn.close()
