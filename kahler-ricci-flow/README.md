[GAT Stacks Lean](../README.md) · [Kähler–Ricci Flow in Stacks](https://ricciflow.org/sitemap/#kahler-ricci-flow) · [Acknowledgments](https://ricciflow.org/acknowledgments/#analysis)

# Kähler–Ricci Flow

[Results in Lean](results.md) · Kähler metrics under the flow.

The Kähler class changes by the cohomology class of the negative Ricci form. If the form is exact, the flow stays in the initial class.

## The heat equation proof in the Ricci-flat case

Let $g_0$ be a Kähler metric with exact Ricci form on a nonempty compact connected Kähler manifold of positive complex dimension. The Kähler–Ricci flow starting at $g_0$ exists for all positive time and converges smoothly to the unique Ricci-flat Kähler metric in the initial Kähler class.

**Complete Lean formalization**

Yuan Liao, with assistance from Claude. Bennett Chow and Peng Lu contributed supporting code for analysis, heat equations and geometry. Bennett Chow and Yuan Liao gave the geometric proof.

[GitHub repository](https://github.com/bennett-chow/calabi-yau-by-kahler-ricci-flow) · [Paper](https://arxiv.org/abs/2611.12800) · [Theorem in Lean](https://github.com/bennett-chow/calabi-yau-by-kahler-ricci-flow/blob/a96e3d00238324dc94b911f120d7979ff71061b7/RicciFlow/Geometry/Flow/RicciFlow/ShermanWeinkoveAssembly.lean#L141-L144) · [Proof guide](https://github.com/bennett-chow/calabi-yau-by-kahler-ricci-flow#follow-the-argument) · [Verify locally](https://github.com/bennett-chow/calabi-yau-by-kahler-ricci-flow#build-and-inspect-the-proof)

## Lean sources

As the metric degenerates, one needs to compare the distances measured on the two sides of the singular time.

### Metric continuity in the analytic minimal model program

**Selected results formalized in Lean**  
Peng Lu and Bennett Chow, with supporting code by Yuan Liao and Ayush Khaitan

The estimates concern the distance on approach to the singular time. Identifying that distance with the outgoing distance remains open in this development.

Yuan Liao formalized [weak compactness](../projects/MMP/RicciFlow/Analysis/Sobolev/ScalarH1WeakCompactness.lean) and [strong recovery](../projects/MMP/RicciFlow/Analysis/Sobolev/ScalarH1StrongRecovery.lean) in the scalar Sobolev space H¹.

[GitHub repository](../projects/MMP/README.md) · [Source in Lean](../projects/MMP/RicciFlow/Analysis/Parabolic/MovingMass/Proof/OriginalNativeProofCorrespondence.lean) · [Earlier work](../projects/MMP/README.md#earlier-work)

### Moving mass and the heat equation

**Selected results formalized in Lean**  
Bennett Chow, Peng Lu, Yuan Liao and Ayush Khaitan

The moving-mass argument gathers the estimates along the incoming flow. The passage to a metric across the transition requires additional identifications.

[GitHub repository](../projects/MMPEarly/README.md) · [Source in Lean](../projects/MMPEarly/RicciFlow/Analysis/Parabolic/MovingMass/Proof/OriginalNativeProofCorrespondence.lean) · [Earlier work](../projects/MMPEarly/README.md#earlier-work)

### Recovery of terminal distances

**Selected results formalized in Lean**  
Bennett Chow and the RicciFlow contributors

The scalar comparison bounds the derivative of a distance under the specified recovery estimates. An application has to furnish these estimates.

[GitHub repository](../projects/MMPFinal/README.md) · [Source in Lean](../projects/MMPFinal/RicciFlow/AnalyticMMP/TerminalMetric/ScalarRecovery.lean) · [Earlier work](../projects/MMPFinal/README.md#earlier-work)

[Source credits and versions](../projects/CREDITS.md)

## The incoming metric on a prescribed segment

**Work in progress**  
Peng Lu and Bennett Chow, with Codex assistance

For the prescribed interpolation in complex dimension at least two, the source formulates the incoming trace on the regular locus. The two-sided distance comparison across the singular time remains a separate requirement.

Yuan Liao formalized [weak compactness](../projects/Incoming/RicciFlow/Analysis/Sobolev/ScalarH1WeakCompactness.lean) in the scalar Sobolev space H¹.

[GitHub repository](../projects/Incoming/README.md) · [Source in Lean](../projects/Incoming/FixedIncoming.lean#L88) · [Earlier work](../projects/Incoming/README.md#earlier-work)
