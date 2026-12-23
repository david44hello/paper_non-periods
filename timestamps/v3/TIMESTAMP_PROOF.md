# Cryptographic Timestamp Proof — paper_non-periods (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_non-periods (v3)`
- **Proof Package Generated:** `2026-12-23 21:43:45 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `6f0c0d80e4fb818fc627efb0e5605103c60b3c318358abf37e153a74ecfde5b5`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 21:43:43 UTC** (signed by DigiCert, serial `0x59FDDF78FD862670BEC6679FEA270BE7`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 21:43 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Non_periods_v3.pdf` | 834,330 | `824d2665907073f5739dab8c8f83e38364dbb4238f23462b0cad81750c3fbc88` |
| `Non_periods_v3.tex` | 182,777 | `42268637b2566ba9db11315976b26827742299320f5825635dd820d87cf31318` |
| `Non_periods_v3_source.zip` | 57,689 | `d83ff779d0448ab687abb827234a189e7c77fcf31368b32ad4b167719cfd0aba` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `6f0c0d80e4fb818fc627efb0e5605103c60b3c318358abf37e153a74ecfde5b5`) at **`2026-12-23 21:43:43 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Non_periods_v3.pdf.tsr` certifies `Non_periods_v3.pdf` (SHA-256 `824d2665907073f5739dab8c8f83e38364dbb4238f23462b0cad81750c3fbc88`) at **`2026-12-23 21:43:43 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `6f0c0d80e4fb818fc627efb0e5605103c60b3c318358abf37e153a74ecfde5b5`) — **Pending Bitcoin confirmation — submitted 2026-12-23 21:43 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Non_periods_v3.pdf.ots` certifies `Non_periods_v3.pdf` (SHA-256 `824d2665907073f5739dab8c8f83e38364dbb4238f23462b0cad81750c3fbc88`) — **Pending Bitcoin confirmation — submitted 2026-12-23 21:43 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25581026
- **GitHub:** https://github.com/david44hello/paper_non-periods/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25581026`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_non-periods/tree/v3`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_non-periods`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_non-periods (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Non_periods_v3.pdf` and `Non_periods_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
