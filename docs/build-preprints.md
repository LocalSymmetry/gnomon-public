# Build the preprint PDFs

From the repository root, run:

    bash docs/build-preprints.sh

You need a working TeX Live distribution and `latexmk`. On Debian/Ubuntu,
the required packages are available as `latexmk`, `texlive-latex-extra`,
`texlive-fonts-recommended`, and `lmodern`. The build uses pdfLaTeX, the
checked-in figures, and no shell escape. It writes both PDFs beside their
sources after both builds succeed, leaving auxiliary files outside the
checkout.

| Manuscript | Source | PDF |
| --- | --- | --- |
| Gauge-Calibrated and Prior-Anchored Attention Compaction | [main.tex](../preprints/gauge-calibrated-kv-compaction/main.tex) · [theory appendix](../preprints/gauge-calibrated-kv-compaction/paper2_theory_backbone.tex) | [PDF](../preprints/gauge-calibrated-kv-compaction/gauge-calibrated-kv-compaction.pdf) |
| Target-Priced Neural Signal Acquisition | [main.tex](../preprints/neural-signal-discovery-and-info-theory/paper1/main.tex) | [PDF](../preprints/neural-signal-discovery-and-info-theory/paper1/target-priced-neural-signal-acquisition.pdf) |

The remaining Markdown preprints are web editions. Building the PDFs checks
the typesetting and references; it does not replay the math or experiments.
