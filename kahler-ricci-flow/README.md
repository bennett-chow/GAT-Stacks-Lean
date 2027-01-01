[GAT Stacks Lean](../README.md) · [Kähler–Ricci Flow in Stacks](https://ricciflow.org/sitemap/#kahler-ricci-flow)

# Kähler–Ricci Flow

The Kähler class changes by the cohomology class of the negative Ricci form. If the form is exact, the flow stays in the initial class.

## The heat equation proof in the Ricci-flat case

Let $g_0$ be a Kähler metric with exact Ricci form on a nonempty compact connected Kähler manifold of positive complex dimension. The Kähler–Ricci flow starting at $g_0$ exists for all positive time and converges smoothly to the unique Ricci-flat Kähler metric in the initial Kähler class.

**Complete Lean formalization**

Yuan Liao, with assistance from Claude. Bennett Chow and Peng Lu contributed supporting code for analysis, heat equations and geometry. Bennett Chow and Yuan Liao gave the geometric proof.

[GitHub repository](https://github.com/bennett-chow/calabi-yau-by-kahler-ricci-flow) · [Paper](https://arxiv.org/abs/2611.12800) · [Theorem in Lean](https://github.com/bennett-chow/calabi-yau-by-kahler-ricci-flow/blob/a96e3d00238324dc94b911f120d7979ff71061b7/RicciFlow/Geometry/Flow/RicciFlow/ShermanWeinkoveAssembly.lean#L141-L144) · [Proof guide](https://github.com/bennett-chow/calabi-yau-by-kahler-ricci-flow#follow-the-argument) · [Verify locally](https://github.com/bennett-chow/calabi-yau-by-kahler-ricci-flow#build-and-inspect-the-proof)
