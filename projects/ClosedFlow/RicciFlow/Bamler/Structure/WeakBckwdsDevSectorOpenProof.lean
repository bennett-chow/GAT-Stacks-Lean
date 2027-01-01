/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevChildren
import DifferentialGeometry.Topology.Manifold.SubmersionOpenMap

/-! # Child (5) of the flat development: the cone sector is open

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
implicit at line 7297. `WeakBckwdsDevSectorOpenStatement` (`WeakBckwdsDevChildren.lean`,
child (5)) is proved here from the fields of `SplitConeLimitGen` alone.

* `SplitConeLimitGen.mfderiv_cone_injective`: in a link chart, the differential of the cone
  map at a point with `r > 0` is injective, since by `cone_isometry` it pulls `g∞` back to
  `dr² + r² g^N + |dy|²`, which is positive definite for `r > 0`.
* `weakBckwdsDevSectorOpen`: for `k = n - 2` and a one-dimensional link the source and target
  dimensions agree (`1 + 1 + (n - 2) = n`), so the differential is onto and the cone map
  sends neighbourhoods to neighbourhoods (the submersion open-map theorem); components of the
  link are open, so the sector is a neighbourhood of each of its points.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- In a link chart, the differential of the cone map at a point with `r > 0` is injective:
`cone_isometry` pulls the limit metric back to `dr² + r² g^N + |dy|²`. -/
theorem SplitConeLimitGen.mfderiv_cone_injective {n k : ℕ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ}
    {t : ℕ → ℝ} (L : SplitConeLimitGen n k 1 X y t)
    {c : OpenPartialHomeomorph L.Link (EuclideanSpace ℝ (Fin 1))}
    (hc : c ∈ atlas (EuclideanSpace ℝ (Fin 1)) L.Link)
    {z : EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin k)}
    (hz : z ∈ c.target ×ˢ (Ioi (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin k))))) :
    Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin k))
      (𝓡 n) (fun z => L.cone (c.symm z.1, z.2.1, z.2.2)) z) := by
  rw [injective_iff_map_eq_zero]
  intro (v : EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin k)) hv
  have hiso := L.cone_isometry c hc z hz v v
  rw [hv] at hiso
  simp only [map_zero] at hiso
  set D := mfderiv (𝓡 1) (𝓡 1) c.symm z.1 with hD
  have hr : 0 < z.2.1 := hz.2.1
  have hg : 0 ≤ L.linkMetric.inner (c.symm z.1) (D v.1) (D v.1) := by
    by_cases h0 : D v.1 = 0
    · rw [h0]
      simp
    · exact (L.linkMetric.pos _ _ h0).le
  have hb : 0 ≤ @inner ℝ _ _ v.2.2 v.2.2 := real_inner_self_nonneg
  have ha : 0 ≤ v.2.1 * v.2.1 := mul_self_nonneg _
  have hr2 : 0 < z.2.1 ^ 2 := by positivity
  have h1 : v.2.1 * v.2.1 = 0 := by nlinarith
  have h2 : L.linkMetric.inner (c.symm z.1) (D v.1) (D v.1) = 0 := by
    have : z.2.1 ^ 2 * L.linkMetric.inner (c.symm z.1) (D v.1) (D v.1) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hr2.ne'
    · exact h
  have h3 : @inner ℝ _ _ v.2.2 v.2.2 = 0 := by nlinarith
  have hDv : D v.1 = 0 := by
    by_contra hne
    exact (L.linkMetric.pos _ _ hne).ne' h2
  have hv1 : v.1 = 0 := by
    have hcomp := (mdifferentiable_of_mem_atlas (I := 𝓡 1) hc).comp_symm_deriv hz.1
    have h := DFunLike.congr_fun hcomp v.1
    change mfderiv (𝓡 1) (𝓡 1) c (c.symm z.1) (D v.1) = v.1 at h
    rw [hDv, map_zero] at h
    exact h.symm
  have hv21 : v.2.1 = 0 := mul_self_eq_zero.1 h1
  have hv22 : v.2.2 = 0 := inner_self_eq_zero.1 h3
  exact Prod.ext hv1 (Prod.ext hv21 hv22)

/-- **Child (5): the cone sector is open** (Bamler III, implicit at line 7297). -/
theorem weakBckwdsDevSectorOpen : WeakBckwdsDevSectorOpenStatement.{u} E := by
  intro n h2n X y t L θ₀
  have : LocallyConnectedSpace L.Link :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) L.Link
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨p, ⟨hpc, hpr⟩, rfl⟩
  set c := chartAt (EuclideanSpace ℝ (Fin 1)) p.1 with hc_def
  have hc : c ∈ atlas (EuclideanSpace ℝ (Fin 1)) L.Link := chart_mem_atlas _ _
  have hp1 : p.1 ∈ c.source := mem_chart_source _ _
  set O : Set (EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin (n - 2))) :=
    c.target ×ˢ (Ioi (0 : ℝ) ×ˢ univ) with hO_def
  have hO : IsOpen O := c.open_target.prod (isOpen_Ioi.prod isOpen_univ)
  set z0 : EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin (n - 2)) :=
    (c p.1, p.2.1, p.2.2) with hz0_def
  have hz0 : z0 ∈ O := ⟨c.map_source hp1, hpr, trivial⟩
  have hφz0 : L.cone (c.symm z0.1, z0.2.1, z0.2.2) = L.cone p := by
    simp only [hz0_def, c.left_inv hp1]
  have hsm : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin (n - 2)))
      (𝓡 n) 1 (fun z => L.cone (c.symm z.1, z.2.1, z.2.2)) z0 :=
    ((L.cone_smooth c hc).contMDiffAt (hO.mem_nhds hz0)).of_le (by simp)
  have hinj := L.mfderiv_cone_injective hc hz0
  have hfin : Module.finrank ℝ
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin (n - 2))) z0) =
      Module.finrank ℝ (TangentSpace (𝓡 n) (L.cone (c.symm z0.1, z0.2.1, z0.2.2))) := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin (n - 2))) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
    rw [Module.finrank_prod, Module.finrank_prod, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, Module.finrank_self]
    omega
  have : FiniteDimensional ℝ
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin (n - 2))) z0) :=
    inferInstanceAs
      (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin (n - 2))))
  have : FiniteDimensional ℝ (TangentSpace (𝓡 n) (L.cone (c.symm z0.1, z0.2.1, z0.2.2))) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin
    (f := (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin (n - 2))) (𝓡 n)
      (fun z => L.cone (c.symm z.1, z.2.1, z.2.2)) z0).toLinearMap)).mp hinj
  have hmap := DifferentialGeometry.Topology.map_nhds_eq_of_mfderiv_surjective_at hsm hsurj
  rw [← hφz0, ← hmap, mem_map]
  have hU : (c.target ∩ c.symm ⁻¹' connectedComponent θ₀) ×ˢ
      (Ioi (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin (n - 2))))) ∈ 𝓝 z0 := by
    refine IsOpen.mem_nhds ((c.isOpen_inter_preimage_symm isOpen_connectedComponent).prod
      (isOpen_Ioi.prod isOpen_univ)) ⟨⟨c.map_source hp1, ?_⟩, hpr, trivial⟩
    change c.symm (c p.1) ∈ connectedComponent θ₀
    rw [c.left_inv hp1]
    exact hpc
  filter_upwards [hU] with z hz
  exact ⟨(c.symm z.1, z.2.1, z.2.2), ⟨hz.1.2, hz.2.1⟩, rfl⟩

end RicciFlow.Bamler.Structure
