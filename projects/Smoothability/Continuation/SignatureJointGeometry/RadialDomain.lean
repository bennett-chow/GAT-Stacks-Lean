import Continuation.SignatureJointGeometry.LocalChart

/-! A common open parameter domain for the original radial family with moving center. -/
noncomputable section
open Bundle Manifold Set Filter Function
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.Exponential
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Every neighborhood of a center contains a jointly smooth family of original radial
paths for all nearby centers and sufficiently small velocities. The open time interval
contains the whole unit segment, and all paths remain in the original exponential domain. -/
theorem exists_expMap_radial_chart_domain (g : SmoothRiemannianMetric I M)
    (e : Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e] {c : M} (hc : c ∈ e.baseSet)
    {B : Set M} (hB : IsOpen B) (hcB : c ∈ B) :
    let κ := extChartAt I c
    let γ : (E × E) → ℝ → M := fun p t =>
      expMap g (κ.symm p.1) (e.symmL ℝ (κ.symm p.1) (t • p.2))
    ∃ Ω : Set (E × E), IsOpen Ω ∧ (κ c, 0) ∈ Ω ∧
      (∀ p ∈ Ω, p.1 ∈ κ.target ∧ κ.symm p.1 ∈ e.baseSet) ∧
      (∀ p, γ p 0 = κ.symm p.1) ∧
      ContMDiffOn 𝓘(ℝ, (E × E) × ℝ) I ∞ (uncurry γ) (Ω ×ˢ Ioo (-1 : ℝ) 2) ∧
      ∀ p ∈ Ω, ∀ t ∈ Icc (-1 : ℝ) 2,
        γ p t ∈ B ∧ e.symmL ℝ (κ.symm p.1) (t • p.2) ∈ expDomain g (κ.symm p.1) := by
  dsimp only
  let κ := extChartAt I c
  obtain ⟨S, hS, hcS, hSe, r, hr, χ, hs, hO, hf, hχ, -, -, hdom, -, -⟩ :=
    exists_expMap_trivialization_chart g e hc (isOpen_univ.prod hB) ⟨mem_univ c, hcB⟩
  let A := κ.target ∩ κ.symm ⁻¹' S
  let Ω := A ×ˢ Metric.ball (0 : E) r
  have hA : IsOpen A :=
    (contMDiffOn_extChartAt_symm (I := I) (n := ∞) c).continuousOn.isOpen_inter_preimage
      (isOpen_extChartAt_target c) hS
  have hcA : κ c ∈ A :=
    ⟨mem_extChartAt_target c, by
      change κ.symm (κ c) ∈ S
      rw [κ.left_inv (mem_extChartAt_source c)]
      exact hcS⟩
  have hscaled (p : E × E) (hp : p ∈ Ω) (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 2) :
      (κ.symm p.1, t • p.2) ∈ χ.source := by
    rw [hs]
    refine ⟨hp.1.2, ?_⟩
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs]
    have ht' : |t| ≤ 2 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
    have hv : ‖p.2‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hp.2
    exact (mul_le_mul_of_nonneg_right ht' (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_left hv (by norm_num))
  have hbase : ContMDiffOn 𝓘(ℝ, (E × E) × ℝ) I ∞
      (fun q => κ.symm q.1.1) (Ω ×ˢ Ioo (-1 : ℝ) 2) :=
    (contMDiffOn_extChartAt_symm (I := I) c).comp
      (contDiff_fst.comp contDiff_fst).contMDiff.contMDiffOn (fun _ hq => hq.1.1.1)
  have harg : ContMDiffOn 𝓘(ℝ, (E × E) × ℝ) (I.prod 𝓘(ℝ, E)) ∞
      (fun q => (κ.symm q.1.1, q.2 • q.1.2)) (Ω ×ˢ Ioo (-1 : ℝ) 2) :=
    hbase.prodMk (contDiff_snd.smul (contDiff_snd.comp contDiff_fst)).contMDiff.contMDiffOn
  refine ⟨Ω, hA.prod Metric.isOpen_ball, ⟨hcA, Metric.mem_ball_self hr⟩,
    (fun p hp => ⟨hp.1.1, hSe hp.1.2⟩), ?_, ?_, ?_⟩
  · intro p
    rw [zero_smul, map_zero, expMap_zero]
  · have h := contMDiff_snd.comp_contMDiffOn
      (hχ.comp harg (fun q hq => hscaled q.1 hq.1 q.2 (Ioo_subset_Icc_self hq.2)))
    apply h.congr
    intro q hq
    exact (congrArg Prod.snd (hf _ (hscaled q.1 hq.1 q.2 (Ioo_subset_Icc_self hq.2)))).symm
  · intro p hp t ht
    have hm := hscaled p hp t ht
    have hb := (hO (χ.map_source hm)).2
    rw [hf _ hm] at hb
    exact ⟨hb, hdom _ hm⟩

end DifferentialGeometry.Geometry.Riemannian.Exponential
