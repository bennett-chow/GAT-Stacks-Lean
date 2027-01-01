import SpinCIndex.evidence.ProCutoffPhaseGapConsumer

/-! The CLOSED support of a cutoff derivative amplitude is contained in the
same compact coordinate annulus. Compactness is in the coordinate fiber;
the center parameter itself need not be compact. -/

noncomputable section
open Bundle DifferentialGeometry Set Filter
open DifferentialGeometry.Geometry.Operator
open IndexTheory.SpinCIndex.ProCutoffPhaseGapConsumer
open IndexTheory.SpinCIndex.FamilySupportProbe
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.ProCutoffAnnulusConsumer

variable {E H M P D G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace P] [NormedAddCommGroup D] [ProperSpace D] [Zero G]

/-- An amplitude vanishing wherever both original cutoff derivatives vanish
has its TOPological support inside the actual closed annulus image. The
support condition concerns the amplitude, not a substituted geometric phase. -/
theorem family_cutoff_amplitude_tsupport_annulus
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (g : SmoothRiemannianMetric I M)
    {r : ℝ} (hr : 0 < r)
    {O : Set (P × M)} (hO : IsOpen O) (Φ : P × D → M) (Ψ : P × M → D)
    (hΦ : ContinuousOn Φ (univ ×ˢ Metric.ball (0 : D) (4 * r)))
    (hΨ : ContinuousOn Ψ O) (hright : ∀ z ∈ O, Φ (z.1, Ψ z) = z.2)
    (hleft : ∀ p v, v ∈ Metric.ball (0 : D) (4 * r) → Ψ (p, Φ (p, v)) = v)
    (η : P × M → ℝ)
    (hone : ∀ p v, v ∈ Metric.closedBall (0 : D) r → η (p, Φ (p, v)) = 1)
    (hsupport : tsupport η ⊆ O)
    (houter : tsupport η ⊆ {z | ∃ v ∈ Metric.closedBall (0 : D) (2 * r), z.2 = Φ (z.1, v)})
    (f : P × M → G)
    (hf : ∀ z, f z ≠ 0 → laplacian cov g (fun x => η (z.1, x)) z.2 ≠ 0 ∨
      gradientFun g (fun x => η (z.1, x)) z.2 ≠ 0) :
    tsupport f ⊆ {z | ∃ v ∈ Metric.closedBall (0 : D) (2 * r),
      r ≤ ‖v‖ ∧ z.2 = Φ (z.1, v)} := by
  let K : Set D := Metric.closedBall (0 : D) (2 * r) ∩ {v | r ≤ ‖v‖}
  have hK : IsCompact K := (isCompact_closedBall (0 : D) (2 * r)).inter_right
    (isClosed_le continuous_const continuous_norm)
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hlarge : Metric.closedBall (0 : D) (2 * r) ⊆ Metric.ball (0 : D) (4 * r) :=
    Metric.closedBall_subset_ball (by linarith)
  have hcont : Continuous (fun z : P × K => Φ (z.1, z.2)) :=
    hΦ.comp_continuous
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      (fun z => ⟨mem_univ z.1, hlarge z.2.property.1⟩)
  have hpoint : Function.support f ⊆ {z : P × M | ∃ v : K, z.2 = Φ (z.1, v)} := by
    intro z hz
    obtain ⟨hs, _, hgap⟩ := family_cutoff_derivative_inverse_gap cov g
      hO Φ Ψ hΨ hright η hone hsupport z.1 z.2 (hf z hz)
    obtain ⟨v, hv, he⟩ := houter hs
    have hnorm : r ≤ ‖v‖ := by
      rw [he, hleft z.1 v (hlarge hv)] at hgap
      exact hgap
    exact ⟨⟨v, hv, hnorm⟩, he⟩
  have ht := tsupport_subset_joint_image (fun z : P × K => Φ (z.1, z.2)) hcont f hpoint
  intro z hz
  obtain ⟨v, he⟩ := ht hz
  exact ⟨v, v.property.1, v.property.2, he⟩

#check @family_cutoff_amplitude_tsupport_annulus
#print axioms family_cutoff_amplitude_tsupport_annulus

end IndexTheory.SpinCIndex.ProCutoffAnnulusConsumer
