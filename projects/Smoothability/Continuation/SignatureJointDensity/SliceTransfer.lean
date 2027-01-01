import Continuation.SignatureJointDensity.Germ

/-! Density regularity transfers from a joint smooth chart using only source agreement. -/
noncomputable section
open Bundle Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP 1 P]
  (g : SmoothRiemannianMetric I M)
  (e : OpenPartialHomeomorph (P × E) (P × M))
  (hbase : ∀ p ∈ e.source, (e p).1 = p.1)
  (he : ContMDiffOn (IP.prod 𝓘(ℝ, E)) (IP.prod I) ∞ e e.source)
  (hinv : ContMDiffOn (IP.prod I) (IP.prod 𝓘(ℝ, E)) ∞ e.symm e.target)
  (Φ : P → E → M) (hΦ : ∀ p ∈ e.source, Φ p.1 p.2 = (e p).2)

include hΦ in
omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] [IsManifold IP 1 P] [NormedSpace ℝ E] in
private theorem slice_germ {p : P × E} (hp : p ∈ e.source) :
    Φ p.1 =ᶠ[𝓝 p.2] (fun v => (e (p.1, v)).2) := by
  have hmem : ∀ᶠ v in 𝓝 p.2, (p.1, v) ∈ e.source :=
    (e.open_source.preimage (continuous_const.prodMk continuous_id)).mem_nhds hp
  filter_upwards [hmem] with v hv using hΦ (p.1, v) hv

include hbase he hinv hΦ

omit [IsManifold IP 1 P] in
/-- A family agreeing with a smooth inverse chart only on its source has positive density. -/
theorem paramDensity_pos_of_slice_eq {p : P × E} (hp : p ∈ e.source) :
    0 < paramDensity g (Φ p.1) p.2 := by
  rw [paramDensity_congr_of_eventuallyEq g (slice_germ e Φ hΦ hp)]
  exact paramDensity_slice_pos g e hbase he hinv hp

/-- Source agreement suffices for joint smoothness of the actual normalized density. -/
theorem contMDiffOn_normalizedParamDensity_of_slice_eq
    (hzero : MapsTo (fun p : P × E => (p.1, (0 : E))) e.source e.source) :
    ContMDiffOn (IP.prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun p : P × E => normalizedParamDensity g (Φ p.1) p.2) e.source := by
  apply (contMDiffOn_normalizedParamDensity_slice g e hbase he hinv hzero).congr
  intro p hp
  exact normalizedParamDensity_congr_of_eventuallyEq g
    (slice_germ e Φ hΦ hp) (slice_germ e Φ hΦ (hzero hp))

end DifferentialGeometry.Integral.Measure
