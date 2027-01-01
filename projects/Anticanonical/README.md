[GAT Stacks Lean](../../README.md) · [Complex Geometry](../../complex-geometry/README.md) · [Source credits](../CREDITS.md)

# Curvature of the anticanonical connection

**Selected results formalized in Lean**  
Bennett Chow, with Codex assistance

For a Hermitian metric with parallel complex structure, the induced Levi–Civita connection on the anticanonical bundle has curvature equal to multiplication by −i times the Ricci form. The separate exactness argument assumes the degree-two comparison of classes.

[Read the Lean source](RicciFlow/Geometry/Kahler/AnticanonicalRicciForm.lean#L101)

## Earlier work

This edition draws on the DifferentialGeometry contributors’ work on [connection forms](RicciFlow/Geometry/Connection/TangentFrameCurvature.lean#L1).

[DifferentialGeometry source notices](https://github.com/qinz1yang/differential-geometry/blob/10ddf1ae376ca4679fbeca5631e37de9f1a32342/NOTICE) · [Related work](../CREDITS.md#differentialgeometry-and-its-sources) · [Acknowledgments and Contributors](https://ricciflow.org/acknowledgments/)

## Sources and scope

The calculation first identifies the action on the determinant line with the trace of tangent curvature. The Ricci-form formula then gives the scalar action.

This extension uses the supporting geometry in the [Calabi–Yau library](https://github.com/bennett-chow/calabi-yau-by-kahler-ricci-flow/tree/29ff62099043df6dced2cea0a1863d1fe751d156). Yuan Liao carried out that Claude-assisted formalization of the proof by Bennett Chow and Yuan Liao, with supporting code by Bennett Chow and Peng Lu. The extra connection calculation is distinct from the convergence proof. Its imports from that library match the files in the linked edition.

The [whole-chart comparison](Comparison/ChernWeilComparison/WholeChart.lean) and [exactness implication](Comparison/ChernWeilComparison/Exactness.lean) form a separate source selection. They additionally use [IndexTheory](../Donaldson/IndexTheory) and [determinant-line code](../Determinant/SpinCIndex). The configuration in this directory belongs to the RicciFlow extension alone. This is a reading copy with external imports.

[Source hashes](SHA256SUMS) identify this edition. This publication adds no new proof verification.
