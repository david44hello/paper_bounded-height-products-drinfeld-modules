# Cryptographic Timestamp Proof — paper_bounded-height-products-drinfeld-modules (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_bounded-height-products-drinfeld-modules (v3)`
- **Proof Package Generated:** `2026-12-23 16:31:39 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `a0349d93d6b6fa46547a738ab0c83a1b28f708ed061f69e8f771bd6d2a8a9ec9`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 16:31:38 UTC** (signed by DigiCert, serial `0xC5C210B75FD0CB65237C8717C723BA45`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 16:31 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `bounded_height_products_drinfeld_modules_v3_frozen.pdf` | 772,377 | `3b7ae0dc97987c0f13ac7570a9aa228250223923807e69e17aaebdbacafa745a` |
| `bounded_height_products_drinfeld_modules_v3_source.zip` | 47,698 | `22b5d85aa47f7ce39a88bec71ede9270d8ecfff951b9935f40c38e528bac4c00` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `a0349d93d6b6fa46547a738ab0c83a1b28f708ed061f69e8f771bd6d2a8a9ec9`) at **`2026-12-23 16:31:38 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `bounded_height_products_drinfeld_modules_v3_frozen.pdf.tsr` certifies `bounded_height_products_drinfeld_modules_v3_frozen.pdf` (SHA-256 `3b7ae0dc97987c0f13ac7570a9aa228250223923807e69e17aaebdbacafa745a`) at **`2026-12-23 16:31:38 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `a0349d93d6b6fa46547a738ab0c83a1b28f708ed061f69e8f771bd6d2a8a9ec9`) — **Pending Bitcoin confirmation — submitted 2026-12-23 16:31 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `bounded_height_products_drinfeld_modules_v3_frozen.pdf.ots` certifies `bounded_height_products_drinfeld_modules_v3_frozen.pdf` (SHA-256 `3b7ae0dc97987c0f13ac7570a9aa228250223923807e69e17aaebdbacafa745a`) — **Pending Bitcoin confirmation — submitted 2026-12-23 16:31 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25572667
- **GitHub:** https://github.com/david44hello/paper_bounded-height-products-drinfeld-modules/tree/v3
- **Wayback Machine** (`https://zenodo.org/records/25572667`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_bounded-height-products-drinfeld-modules/tree/v3`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_bounded-height-products-drinfeld-modules`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_bounded-height-products-drinfeld-modules (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `bounded_height_products_drinfeld_modules_v3_frozen.pdf` and `bounded_height_products_drinfeld_modules_v3_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
