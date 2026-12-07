# Reference manuscript for Lean

*Self-Similar Pinch-Off for Axisymmetric Stokes Flow*. This is the 42-page edition used for the Lean formalization, with the cutoff-dependent radius in Proposition C.1. The release copy clears the title-page author line and the author metadata and preserves the mathematical text and statement numbering. Later manuscript versions will appear on arXiv.

- PDF SHA-256 `2e8e5bb61b04a687d3ce8465219fe3d4d70c90105f04e8e6142f1c9512ae44a2`
- The `manuscript/` directory contains the 16 active TeX sources. Build from that directory with `SOURCE_DATE_EPOCH=1796342400 FORCE_SOURCE_DATE=1 TZ=UTC latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=../build stokes-pinch-off.tex`.
- The [claim map](../formalization/claim-map.tsv) gives the printed labels, pages, source locations, and the corresponding target Lean modules.
