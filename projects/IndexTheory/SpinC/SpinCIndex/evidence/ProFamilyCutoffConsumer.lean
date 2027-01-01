import SpinCIndex.evidence.FamilyEngineProbe

/-! Construct the actual joint cutoff from a retained chart family/inverse.
The center parameter is an open manifold, not a compact parameter set. Compact
coordinate fibers prove support containment and justify smooth zero extension. -/

noncomputable section
open Bundle DifferentialGeometry Set Filter
open scoped Manifold ContDiff Topology
open IndexTheory.SpinCIndex.FamilySupportProbe
open IndexTheory.SpinCIndex.FamilyCutoffProbe
namespace IndexTheory.SpinCIndex.ProFamilyCutoffConsumer

variable {E H M EP HP P D : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]

/-- Totalize the specified coordinate bump by zero outside the actual domain. -/
def familyCutoff (O : Set (P × M)) (Ψ : P × M → D) (β : ContDiffBump (0 : D))
    (z : P × M) : ℝ := by
  classical
  exact if z ∈ O then β (Ψ z) else 0

omit [T2Space M] [ChartedSpace H M] [ChartedSpace HP P]
  [TopologicalSpace M] [TopologicalSpace P] in
theorem familyCutoff_eq {O : Set (P × M)} (Ψ : P × M → D)
    (β : ContDiffBump (0 : D)) {z : P × M} (hz : z ∈ O) :
    familyCutoff O Ψ β z = β (Ψ z) := by
  simp only [familyCutoff, ite_eq_left hz]

omit [T2Space M] in
/-- Local regularity of the actual inverse gives local smoothness of this cutoff. -/
theorem familyCutoff_contMDiffOn {O : Set (P × M)} (Ψ : P × M → D)
    (β : ContDiffBump (0 : D))
    (hΨ : ContMDiffOn (IP.prod I) 𝓘(ℝ, D) ∞ Ψ O) :
    ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (familyCutoff O Ψ β) O := by
  exact (β.contDiff.contMDiff.comp_contMDiffOn hΨ).congr
    (fun z hz => familyCutoff_eq Ψ β hz)

/-- Construct a smooth cutoff equal to one on the smaller coordinate ball.
Its topological support lies in the image of the radius-2r closed ball and
strictly inside the SAME radius-4r chart family. No global uncut-section or
outside-inverse regularity is assumed. -/
theorem smooth_familyCutoff_exists {r : ℝ} (hr : 0 < r)
    (O : Set (P × M)) (hO : IsOpen O) (Φ : P × D → M) (Ψ : P × M → D)
    (hΦ : ContMDiffOn (IP.prod 𝓘(ℝ, D)) I ∞ Φ
      (univ ×ˢ Metric.ball (0 : D) (4 * r)))
    (hΨ : ContMDiffOn (IP.prod I) 𝓘(ℝ, D) ∞ Ψ O)
    (hforward : ∀ p v, v ∈ Metric.ball (0 : D) (4 * r) → (p, Φ (p, v)) ∈ O)
    (hleft : ∀ p v, v ∈ Metric.ball (0 : D) (4 * r) → Ψ (p, Φ (p, v)) = v)
    (hright : ∀ z ∈ O, Φ (z.1, Ψ z) = z.2) :
    ∃ χ : P × M → ℝ,
      (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) ∧
      ContMDiff (IP.prod I) 𝓘(ℝ, ℝ) ∞ χ ∧
      (∀ p v, v ∈ Metric.closedBall (0 : D) r → χ (p, Φ (p, v)) = 1) ∧
      tsupport χ ⊆ {z | ∃ v ∈ Metric.closedBall (0 : D) (2 * r), z.2 = Φ (z.1, v)} ∧
      tsupport χ ⊆ O := by
  let β : ContDiffBump (0 : D) := ⟨r, 2 * r, hr, by linarith⟩
  let χ := familyCutoff O Ψ β
  let K := Metric.closedBall (0 : D) (2 * r)
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : D) (2 * r))
  have hsmall : Metric.closedBall (0 : D) r ⊆ Metric.ball (0 : D) (4 * r) :=
    Metric.closedBall_subset_ball (by linarith)
  have hlarge : K ⊆ Metric.ball (0 : D) (4 * r) :=
    Metric.closedBall_subset_ball (by linarith)
  have hf : Continuous (fun z : P × K => Φ (z.1, z.2)) :=
    hΦ.continuousOn.comp_continuous
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      (fun z => ⟨mem_univ z.1, hlarge z.2.property⟩)
  have hsupport : Function.support χ ⊆ {z : P × M | ∃ v : K, z.2 = Φ (z.1, v)} := by
    intro z hz
    change χ z ≠ 0 at hz
    have hzO : z ∈ O := by
      by_contra h
      exact hz (by simp only [χ, familyCutoff, ite_eq_right h])
    have hb : β (Ψ z) ≠ 0 := by
      simpa only [χ, familyCutoff_eq Ψ β hzO] using hz
    have hv : Ψ z ∈ Metric.ball (0 : D) (2 * r) := by
      exact (β.support_eq ▸ hb)
    exact ⟨⟨Ψ z, Metric.ball_subset_closedBall hv⟩, (hright z hzO).symm⟩
  have ht := tsupport_subset_joint_image (fun z : P × K => Φ (z.1, z.2)) hf χ hsupport
  have htO : tsupport χ ⊆ O := by
    intro z hz
    obtain ⟨v, hv⟩ := ht hz
    have h := hforward z.1 v (hlarge v.property)
    simpa only [← hv] using h
  have hlocal := familyCutoff_contMDiffOn Ψ β hΨ
  have hsmooth : ContMDiff (IP.prod I) 𝓘(ℝ, ℝ) ∞ χ := by
    apply contMDiff_of_contMDiffOn_union_of_isOpen hlocal ?_ ?_ hO
      (isOpen_compl_iff.mpr (isClosed_tsupport χ))
    · exact contMDiffOn_const.congr (fun z hz => image_eq_zero_of_notMem_tsupport hz)
    · exact Set.compl_subset_iff_union.mp (Set.compl_subset_compl.mpr htO)
  refine ⟨χ, ?_, hsmooth, ?_, ?_, htO⟩
  · intro z
    by_cases hz : z ∈ O
    · rw [show χ z = β (Ψ z) from familyCutoff_eq Ψ β hz]
      exact ⟨β.nonneg, β.le_one⟩
    · simp only [χ, familyCutoff, ite_eq_right hz, le_refl, zero_le_one, and_self]
  · intro p v hv
    rw [show χ (p, Φ (p, v)) = β (Ψ (p, Φ (p, v))) from
      familyCutoff_eq Ψ β (hforward p v (hsmall hv)), hleft p v (hsmall hv)]
    exact β.one_of_mem_closedBall hv
  · intro z hz
    obtain ⟨v, hv⟩ := ht hz
    exact ⟨v, v.property, hv⟩

#check @familyCutoff
#print axioms familyCutoff
#check @familyCutoff_eq
#print axioms familyCutoff_eq
#check @familyCutoff_contMDiffOn
#print axioms familyCutoff_contMDiffOn
#check @smooth_familyCutoff_exists
#print axioms smooth_familyCutoff_exists

end IndexTheory.SpinCIndex.ProFamilyCutoffConsumer
