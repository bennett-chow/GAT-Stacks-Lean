import Continuation.SignatureJointGeometry.Regularity

/-! Original exponential coordinates for a jointly varying center and vector. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.Exponential
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- A local exponential chart can be chosen inside any diagonal neighborhood, with a product
source and a positive vector-ball margin. Both directions are jointly smooth. The forward map,
base of the inverse, center and original exponential domain are explicitly retained. -/
theorem exists_expMap_trivialization_chart (g : SmoothRiemannianMetric I M)
    (e : Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e] {c : M} (hc : c ∈ e.baseSet)
    {O : Set (M × M)} (hO : IsOpen O) (hcO : (c, c) ∈ O) :
    ∃ S : Set M, IsOpen S ∧ c ∈ S ∧ S ⊆ e.baseSet ∧ ∃ r > 0,
      ∃ χ : OpenPartialHomeomorph (M × E) (M × M),
        χ.source = S ×ˢ Metric.ball 0 (2 * r) ∧ χ.target ⊆ O ∧
        (∀ z ∈ χ.source, χ z = (z.1, expMap g z.1 (e.symmL ℝ z.1 z.2))) ∧
        ContMDiffOn (I.prod 𝓘(ℝ, E)) (I.prod I) ∞ χ χ.source ∧
        ContMDiffOn (I.prod I) (I.prod 𝓘(ℝ, E)) ∞ χ.symm χ.target ∧
        (S ×ˢ Metric.closedBall 0 r ⊆ χ.source) ∧
        (∀ z ∈ χ.source, e.symmL ℝ z.1 z.2 ∈ expDomain g z.1) ∧
        (∀ q ∈ χ.target, (χ.symm q).1 = q.1) ∧
        (∀ x ∈ S, (x, x) ∈ χ.target ∧ χ.symm (x, x) = (x, 0)) := by
  obtain ⟨Ψ, hcΨ, hΨ⟩ := isLocalDiffeomorphAt_expMap_prodMk_proj g c
  let A := e.toOpenPartialHomeomorph.symm.trans Ψ.toOpenPartialHomeomorph
  let D := {z : TangentBundle I M | z.2 ∈ expDomain g z.proj}
  let Q := (A.source ∩ A ⁻¹' O) ∩
    (e.target ∩ e.toOpenPartialHomeomorph.symm ⁻¹' D)
  have hQ : IsOpen Q :=
    (A.continuousOn.isOpen_inter_preimage A.open_source hO).inter
      (e.toOpenPartialHomeomorph.symm.continuousOn.isOpen_inter_preimage
        e.open_target (isOpen_expDomain_tangentBundle g))
  have he0 : e.toOpenPartialHomeomorph.symm (c, (0 : E)) =
      zeroSection E (TangentSpace I) c := by
    rw [← e.mk_symm hc, ← e.symmL_apply (R := ℝ) hc, map_zero]
    rfl
  have hcA : (c, (0 : E)) ∈ A.source := by
    refine ⟨e.mem_target.mpr hc, ?_⟩
    change e.toOpenPartialHomeomorph.symm (c, 0) ∈ Ψ.source
    rwa [he0]
  have hA0 : A (c, (0 : E)) = (c, c) := by
    change Ψ (e.toOpenPartialHomeomorph.symm (c, 0)) = _
    rw [he0, ← hΨ hcΨ]
    exact Prod.ext rfl (expMap_zero g c)
  have hcQ : (c, (0 : E)) ∈ Q :=
    ⟨⟨hcA, by change A (c, 0) ∈ O; rwa [hA0]⟩, e.mem_target.mpr hc, by
      rw [mem_preimage, he0]
      exact zero_mem_expDomain g c⟩
  have hnhds := hQ.mem_nhds hcQ
  rw [nhds_prod_eq] at hnhds
  obtain ⟨B, hB, T, hT, hBT⟩ := Filter.mem_prod_iff.mp hnhds
  obtain ⟨S, hSB, hS, hcS⟩ := mem_nhds_iff.mp hB
  obtain ⟨R, hR, hTR⟩ := Metric.mem_nhds_iff.mp hT
  let U := S ×ˢ Metric.ball (0 : E) R
  have hUQ : U ⊆ Q := fun z hz => hBT ⟨hSB hz.1, hTR hz.2⟩
  have hUA : U ⊆ A.source := fun z hz => (hUQ hz).1.1
  have hSe : S ⊆ e.baseSet := by
    intro x hx
    have hz : (x, (0 : E)) ∈ U := ⟨hx, Metric.mem_ball_self hR⟩
    exact e.mem_target.mp (hUQ hz).2.1
  let χ := A.restrOpen U (hS.prod Metric.isOpen_ball)
  have hs : χ.source = U := inter_eq_right.mpr hUA
  have hf (z : M × E) (hz : z ∈ χ.source) :
      χ z = (z.1, expMap g z.1 (e.symmL ℝ z.1 z.2)) := by
    have hzU := hs ▸ hz
    have hze := hSe hzU.1
    change Ψ (e.toOpenPartialHomeomorph.symm z) = _
    have hm : e.toOpenPartialHomeomorph.symm z ∈ Ψ.source := (hUA hzU).2
    rw [← hΨ hm]
    have hez : e.toOpenPartialHomeomorph.symm z =
        (⟨z.1, e.symmL ℝ z.1 z.2⟩ : TangentBundle I M) := by
      rw [← e.mk_symm hze, ← e.symmL_apply (R := ℝ) hze]
    rw [hez]
  refine ⟨S, hS, hcS, hSe, R / 2, half_pos hR, χ, ?_, ?_, hf, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [show (2 : ℝ) * (R / 2) = R by ring] using hs
  · intro q hq
    have h := (hUQ (hs ▸ χ.map_target hq)).1.2
    change A (χ.symm q) ∈ O at h
    change χ (χ.symm q) ∈ O at h
    rwa [χ.right_inv hq] at h
  · exact (Ψ.contMDiffOn_toFun.comp' e.contMDiffOn_symm).mono inter_subset_left
  · exact (e.contMDiffOn.comp' Ψ.contMDiffOn_invFun).mono inter_subset_left
  · intro z hz
    rw [hs]
    refine ⟨hz.1, ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    have hn : ‖z.2‖ ≤ R / 2 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hz.2
    linarith
  · intro z hz
    have hzU := hs ▸ hz
    have hd := (hUQ hzU).2.2
    have hez : e.toOpenPartialHomeomorph.symm z =
        (⟨z.1, e.symmL ℝ z.1 z.2⟩ : TangentBundle I M) := by
      rw [← e.mk_symm (hSe hzU.1), ← e.symmL_apply (R := ℝ) (hSe hzU.1)]
    change e.toOpenPartialHomeomorph.symm z ∈ D at hd
    rw [hez] at hd
    exact hd
  · intro q hq
    have hi := χ.right_inv hq
    rw [hf _ (χ.map_target hq)] at hi
    exact congrArg Prod.fst hi
  · intro x hx
    have hz : (x, (0 : E)) ∈ χ.source := hs.symm ▸ ⟨hx, Metric.mem_ball_self hR⟩
    have hzero : χ (x, (0 : E)) = (x, x) := by
      rw [hf _ hz, map_zero, expMap_zero]
    refine ⟨hzero ▸ χ.map_source hz, ?_⟩
    rw [← hzero]
    exact χ.left_inv hz

end DifferentialGeometry.Geometry.Riemannian.Exponential
