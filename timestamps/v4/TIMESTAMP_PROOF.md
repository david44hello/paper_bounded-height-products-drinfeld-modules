# Cryptographic Timestamp Proof — paper_bounded-height-products-drinfeld-modules (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_bounded-height-products-drinfeld-modules (v4)`
- **Proof Package Generated:** `2026-12-29 22:25:09 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `0d161b8ca2b1d9857b122774431804d9fa9378e43826e831b60147e4a266acb4`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-29 22:25:08 UTC** (signed by DigiCert, serial `0x0706437B37D2FBDDAA7F8ECC5F9DBCDD`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-29 22:25 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `bounded_height_products_drinfeld_modules_v4.pdf` | 746,569 | `1410754ca060410d3b015ae93309d9c76a4342b3090c112238e92236e27a4942` |
| `bounded_height_products_drinfeld_modules_v4.tex` | 178,186 | `b6cc069eb4e21b8de369d359fc085f8fef645c16ab34fcc7a77ea3478cd2739f` |
| `bounded_height_products_drinfeld_modules_v4_source.zip` | 48,327 | `b126e70b5a284b1a38849df53dd3a32b9589073942f9f37830dbf5e0aa8259ec` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `0d161b8ca2b1d9857b122774431804d9fa9378e43826e831b60147e4a266acb4`) at **`2026-12-29 22:25:08 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `bounded_height_products_drinfeld_modules_v4.pdf.tsr` certifies `bounded_height_products_drinfeld_modules_v4.pdf` (SHA-256 `1410754ca060410d3b015ae93309d9c76a4342b3090c112238e92236e27a4942`) at **`2026-12-29 22:25:08 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `0d161b8ca2b1d9857b122774431804d9fa9378e43826e831b60147e4a266acb4`) — **Pending Bitcoin confirmation — submitted 2026-12-29 22:25 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `bounded_height_products_drinfeld_modules_v4.pdf.ots` certifies `bounded_height_products_drinfeld_modules_v4.pdf` (SHA-256 `1410754ca060410d3b015ae93309d9c76a4342b3090c112238e92236e27a4942`) — **Pending Bitcoin confirmation — submitted 2026-12-29 22:25 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25770290
- **GitHub:** https://github.com/david44hello/paper_bounded-height-products-drinfeld-modules/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25770290`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_bounded-height-products-drinfeld-modules/tree/v4`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_bounded-height-products-drinfeld-modules`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `bounded_height_products_drinfeld_modules_v4.pdf` and `bounded_height_products_drinfeld_modules_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
