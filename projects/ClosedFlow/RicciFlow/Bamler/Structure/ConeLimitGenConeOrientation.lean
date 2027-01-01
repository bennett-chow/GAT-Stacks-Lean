/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitGenHessianCone
import RicciFlow.Bamler.Structure.ConeLimitGenRadialCharts
import RicciFlow.Bamler.Structure.ConeLimitImmersedThickeningOrientation

/-! # Orientations of the rows orient the link, dimension `n`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Thm_limit_from_almost_cone`. The mirror of `coneLinkOrientation_of_children`
(`ConeLimitConeOrientation`) over `SplitStaticLimitGen`, with both children discharged:
the immersed-thickening orientation is the proved, dimension-generic
`immersedThickeningOrientation`, and the eventual immersivity of the charts is
`SplitStaticLimitGen.eventually_injective_mfderiv_chart`. For `m + k + 1 = n`, the map
`(x, r, y) ↦ chart i (cone (x, r, y))` is an immersed thickening of the link into the
oriented `n`-manifold row.
-/

set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child 4 in dimension `n` (link orientation), proved.** -/
theorem coneLinkOrientationGen {n k m : ℕ} : ConeLinkOrientationStatementGen.{u} E n k m := by
  intro _hdimE hmk X y t L P hor
  have : NeZero n := ⟨by omega⟩
  have hB := immersedThickeningOrientation.{u, 0, uE, u}
  have hcont : Continuous fun x : P.Link => P.cone (x, 1, 0) :=
    P.cone_continuousOn.comp_continuous (by fun_prop) fun x => by simp
  have hS : IsCompact (range fun x : P.Link => P.cone (x, 1, 0)) := isCompact_range hcont
  obtain ⟨i, hdom, hinj⟩ :=
    ((L.exhausts _ hS).and (L.eventually_injective_mfderiv_chart _ hS)).exists
  have hdim : m + Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin k)) = n := by
    rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
    omega
  refine hB m n (ℝ × EuclideanSpace ℝ (Fin k)) E P.Link (X (L.subsequence i)).data.M hdim
    (hor _) (fun p => L.chart i (P.cone p)) (1, 0) fun c hc => ?_
  let φ : EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin k) → L.Limit :=
    fun z => P.cone (c.symm z.1, z.2.1, z.2.2)
  have hφs : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin k))
      (𝓡 n) ∞ φ (c.target ×ˢ (Ioi 0 ×ˢ univ)) := P.cone_smooth c hc
  have hO : IsOpen (c.target ×ˢ (Ioi (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin k))))) :=
    c.open_target.prod (isOpen_Ioi.prod isOpen_univ)
  have hmem : ∀ z ∈ c.target, ((z, (1, 0)) : EuclideanSpace ℝ (Fin m) × ℝ ×
      EuclideanSpace ℝ (Fin k)) ∈ c.target ×ˢ (Ioi (0 : ℝ) ×ˢ univ) := fun z hz =>
    ⟨hz, show (0 : ℝ) < 1 from one_pos, trivial⟩
  have hdomz : ∀ z, φ (z, (1, 0)) ∈ L.domain i := fun z => hdom ⟨c.symm z, rfl⟩
  refine ⟨(c.target ×ˢ (Ioi 0 ×ˢ univ)) ∩ φ ⁻¹' L.domain i,
    hφs.continuousOn.isOpen_inter_preimage hO (L.domain_open i), ?_, ?_, ?_⟩
  · rintro ⟨z, v⟩ ⟨hz, hv⟩
    rw [mem_singleton_iff] at hv
    subst hv
    exact ⟨hmem z hz, hdomz z⟩
  · exact (L.chart_smooth i).comp (hφs.mono inter_subset_left) fun z hz => hz.2
  · intro z hz
    have hφd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin k))
        (𝓡 n) φ (z, (1, 0)) :=
      (hφs.contMDiffAt (hO.mem_nhds (hmem z hz))).mdifferentiableAt (by simp)
    have hcd : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) (L.chart i) (φ (z, (1, 0))) :=
      ((L.chart_smooth i).contMDiffAt ((L.domain_open i).mem_nhds (hdomz z))).mdifferentiableAt
        (by simp)
    have hsymm : Function.Injective (mfderiv (𝓡 m) (𝓡 m) c.symm z) := by
      have he1 := IsManifold.maximalAtlas_subset_of_le (ENat.LEInfty.out : (1 : ℕ∞ω) ≤ ∞)
        (IsManifold.subset_maximalAtlas (I := 𝓡 m) (n := ∞) hc)
      have hmd : c.MDifferentiable (𝓡 m) (𝓡 m) :=
        ⟨fun x hx => (mdifferentiableAt_of_mem_maximalAtlas he1 hx).mdifferentiableWithinAt,
          fun w hw => (mdifferentiableAt_symm_of_mem_maximalAtlas he1 hw).mdifferentiableWithinAt⟩
      exact hmd.symm.mfderiv_injective hz
    have hφinj : Function.Injective
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin k)) (𝓡 n) φ
          (z, (1, 0))) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hiso := P.cone_isometry c hc (z, (1, 0)) (hmem z hz) v v
      change L.metric.inner _
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin k)) (𝓡 n) φ
            (z, (1, 0)) v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin k)) (𝓡 n) φ
            (z, (1, 0)) v) = _ at hiso
      rw [hv] at hiso
      simp only [map_zero, one_pow, one_mul] at hiso
      have h1 := metric_inner_self_nonneg P.linkMetric (c.symm z)
        (mfderiv (𝓡 m) (𝓡 m) c.symm z v.1)
      have h2 : 0 ≤ inner ℝ v.2.2 v.2.2 := real_inner_self_nonneg
      have ha : v.2.1 = 0 := by nlinarith [mul_self_nonneg v.2.1]
      have hb : inner ℝ v.2.2 v.2.2 = 0 := by nlinarith [mul_self_nonneg v.2.1]
      have hc' : P.linkMetric.inner (c.symm z) (mfderiv (𝓡 m) (𝓡 m) c.symm z v.1)
          (mfderiv (𝓡 m) (𝓡 m) c.symm z v.1) = 0 := by nlinarith [mul_self_nonneg v.2.1]
      have hD : mfderiv (𝓡 m) (𝓡 m) c.symm z v.1 = 0 := by
        by_contra hne
        exact (P.linkMetric.pos _ _ hne).ne' hc'
      have hv1 : v.1 = 0 := hsymm (hD.trans (map_zero _).symm)
      exact Prod.ext hv1 (Prod.ext ha (inner_self_eq_zero.mp hb))
    change Function.Injective (mfderiv _ _ (L.chart i ∘ φ) (z, (1, 0)))
    rw [mfderiv_comp (z, (1, 0)) hcd hφd]
    exact (hinj _ ⟨c.symm z, rfl⟩).comp hφinj

end RicciFlow.Bamler.Structure
