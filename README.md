# A Continuous Equivariant Map That Never Shortens One Distance Is an Isometry, Given Equal Marked Lengths in Negative Curvature

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-31)  
**Permanent record:** https://mathpreprints.org/PKTJT.TCFZB  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25811602  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25811601

## Abstract

Let two closed Riemannian manifolds of negative curvature and dimension at least four have the same marked length spectrum. Burns and Katok conjectured in 1985 that they are isometric. We prove that a continuous map between the universal covers which respects the marking and never shortens one single distance is an isometry. Precisely, if a continuous equivariant map sends every pair of points at distance t to a pair at distance at least t, for one t > 0, then it is an isometry. In the other direction we prove two-sided estimates. The mean speed of every locally Lipschitz map in the marking exceeds one by an amount comparable to the energy excess of the harmonic map plus the distance to the harmonic map, in position and in the full differential, where small distances enter squared and large ones to the first power. The least mean distance between the images of the two ends of a geodesic segment of length t exceeds t by an amount comparable to min(t,1) times the same energy excess, which vanishes only if the marking comes from an isometry. The smooth maps that minimize the mean squared distance converge uniformly to the harmonic map at the rate t² as t tends to zero. We also describe what a counterexample to the conjecture would have to look like. In one fixed coordinate box, every nontrivial free homotopy class would have based loops whose lengths in the two manifolds agree along a hypersurface and separate transversally there. A set of geodesics of positive measure would cross the levels of the Busemann displacement of the harmonic map in both directions. The constants depend only on the dimension and on common curvature bounds, except where we say otherwise. The full Burns–Katok conjecture remains open in dimension four and higher.

## Contents

- `paper/marked_length_spectrum_maps_v1.pdf`: the paper (v1, 267 pages).
- `paper/marked_length_spectrum_maps_v1.tex`: its LaTeX source.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-31 00:35:06 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982386** (`2026-12-31 01:54:22 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
