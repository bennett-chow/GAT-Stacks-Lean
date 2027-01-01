/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ChartScalarOperatorConvergence
import RicciFlow.VolumeDichotomy.SpatialScalarJets

/-! # Compact scalar operator convergence without supplied coefficient bounds -/
noncomputable section
open Set Filter Function DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

private theorem finite_family_bound_on_compact
    {X ι : Type*} [TopologicalSpace X] [Finite ι] {C : Set X} (hC : IsCompact C)
    (f : ι → X → ℝ) (hf : ∀ i, ContinuousOn (f i) C) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ i x, x ∈ C → |f i x| ≤ A := by
  let := Fintype.ofFinite ι
  obtain ⟨A,hA⟩ := hC.exists_bound_of_continuousOn (continuousOn_pi.mpr hf)
  refine ⟨max 0 A,le_max_left _ _,?_⟩
  intro i x hx
  have hi : ‖f i x‖ ≤ ‖fun j => f j x‖ := norm_le_pi_norm (fun j => f j x) i
  have hiabs : |f i x| ≤ ‖fun j => f j x‖ := by
    simpa only [Real.norm_eq_abs] using hi
  exact hiabs.trans ((hA x hx).trans (le_max_right _ _))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- On any compact coordinate cylinder all model coefficient and scalar-jet
bounds follow from joint smoothness. The remaining hypothesis is precisely the
actual covariant metric convergence in the original fixed reference. -/
theorem eventually_scalar_operator_error_on_chart
    (R : SmoothRiemannianMetric I M)
    (G : ℕ → ℝ → SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {S : Set ℝ} (hS : IsCompact S) (hSd : UniqueDiffOn ℝ S)
    (hconv : ∀ K : Set M, IsCompact K → ∀ r : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ S, metricDerivNormSupOn K r (G n t) (g t) R < ε)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2,(g z.1).inner z.2⟩ : Bundle.TotalSpace
        (E →L[ℝ] E →L[ℝ] ℝ) (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (S ×ˢ univ))
    (v : ℝ → M → ℝ)
    (hv : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry v) (S ×ˢ univ))
    (p : M) {Q : Set E} (hQ : IsCompact Q) (hQt : Q ⊆ (extChartAt I p).target)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ∈ S, ∀ x ∈ (chartAt H p).source, extChartAt I p x ∈ Q →
      |laplacian (LeviCivita (G n t)) (G n t) (v t) x -
        laplacian (LeviCivita (g t)) (g t) (v t) x| ≤ ε ∧
      |normGradSqFun (G n t) (v t) x - normGradSqFun (g t) (v t) x| ≤ ε := by
  let W := (extChartAt I p).target
  have hW : IsOpen W := isOpen_extChartAt_target p
  have hprod : IsCompact (S ×ˢ Q) := hS.prod hQ
  let f := fun t z => v t ((extChartAt I p).symm z)
  have hf : ContDiffOn ℝ ∞ (uncurry f) (S ×ˢ W) := scalar_in_chart_contDiffOn v hv p
  have h1 := DifferentialGeometry.Analysis.spatialFDeriv_contDiffOn hSd hW hf
  have h2 := DifferentialGeometry.Analysis.spatialFDeriv_contDiffOn hSd hW h1
  have hgram (i j : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞
      (fun z : ℝ × E => chartGramOnE (g z.1) p i j z.2) (S ×ˢ W) := by
    simpa only [(isOpen_extChartAt_target (I := I) p).interior_eq] using
      chartGramOnE_contDiffOn_of_contMDiffOn g hg p i j
  have hInv (i : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)) : ContinuousOn
      (fun z : ℝ × E => chartInvGramOnE (g z.1) p i.1 i.2 z.2) (S ×ˢ Q) := by
    have hi := chartInvGramOnE_continuousOn_of_contMDiffOn g hg p i.1 i.2
    rw [hW.interior_eq] at hi
    exact hi.mono (Set.prod_mono Subset.rfl hQt)
  have hChr (i : Fin (Module.finrank ℝ E) ×
      (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E))) : ContinuousOn
      (fun z : ℝ × E => chartChristoffel (g z.1) p i.1 i.2.1 i.2.2 z.2) (S ×ˢ Q) := by
    have hi := chartChristoffelOnE_continuousOn_of_contMDiffOn g hg hSd p i.1 i.2.1 i.2.2
    rw [hW.interior_eq] at hi
    exact hi.mono (Set.prod_mono Subset.rfl hQt)
  obtain ⟨A₁,hA₁,hb₁⟩ := finite_family_bound_on_compact hprod _ hInv
  obtain ⟨A₂,hA₂,hb₂⟩ := finite_family_bound_on_compact hprod _ hChr
  have hd (i : Fin (Module.finrank ℝ E)) : ContinuousOn
      (fun z : ℝ × E => fderiv ℝ (f z.1) z.2 (chartModelBasis E i)) (S ×ˢ Q) :=
    (h1.continuousOn.clm_apply continuousOn_const).mono (Set.prod_mono Subset.rfl hQt)
  have he (i : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)) : ContinuousOn
      (fun z : ℝ × E => fderiv ℝ (fderiv ℝ (f z.1)) z.2
        (chartModelBasis E i.1) (chartModelBasis E i.2)) (S ×ˢ Q) :=
    ((h2.continuousOn.clm_apply continuousOn_const).clm_apply continuousOn_const).mono
      (Set.prod_mono Subset.rfl hQt)
  obtain ⟨D₁,hD₁,hd₁⟩ := finite_family_bound_on_compact hprod _ hd
  obtain ⟨D₂,hD₂,hd₂⟩ := finite_family_bound_on_compact hprod _ he
  have hfc (t : ℝ) (ht : t ∈ S) (z : E) (hz : z ∈ Q) : ContDiffAt ℝ 2 (f t) z := by
    have hs : ContDiffOn ℝ ∞ (f t) W := hf.comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun _ hy => ⟨ht,hy⟩)
    exact (hs.contDiffAt (hW.mem_nhds (hQt hz))).of_le (by simp)
  have hop := eventually_chart_scalar_operator_error_le R G g hS.isSeqCompact hconv p hW
    Subset.rfl (fun i j r => (spatial_iteratedFDeriv_contDiffOn
      (G := fun t z => chartGramOnE (g t) p i j z) hSd hW (hgram i j) r).continuousOn)
    hQ hQt f hfc (show 0 ≤ A₁ + A₂ by positivity) (show 0 ≤ D₁ + D₂ by positivity)
    (fun t ht z hz i j => (hb₁ (i,j) (t,z) ⟨ht,hz⟩).trans (by linarith))
    (fun t ht z hz i j k => (hb₂ (i,(j,k)) (t,z) ⟨ht,hz⟩).trans (by linarith))
    (fun t ht z hz i => (hd₁ i (t,z) ⟨ht,hz⟩).trans (by linarith))
    (fun t ht z hz i j => (hd₂ (i,j) (t,z) ⟨ht,hz⟩).trans (by linarith)) hε
  filter_upwards [hop] with n hn
  intro t ht x hx hz
  have hloc : f t ∘ extChartAt I p =ᶠ[𝓝 x] v t := by
    filter_upwards [(isOpen_extChartAt_source (I := I) p).mem_nhds
      (by simpa only [extChartAt_source] using hx)] with y hy
    exact congrArg (v t) ((extChartAt I p).left_inv hy)
  have hsmooth : ContMDiff I 𝓘(ℝ) ∞ (v t) := contMDiffOn_univ.mp
    (hv.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ _ => ⟨ht,mem_univ _⟩))
  have hcomp := hsmooth.contMDiffAt.congr_of_eventuallyEq hloc
  have hLap (q : SmoothRiemannianMetric I M) :=
    laplacian_congr_of_eventuallyEq (LeviCivita q) q hcomp hsmooth.contMDiffAt hloc
  have hGrad (q : SmoothRiemannianMetric I M) :
      normGradSqFun q (f t ∘ extChartAt I p) x = normGradSqFun q (v t) x := by
    unfold normGradSqFun gradFun
    rw [hloc.mfderiv_eq]
    simp only [tangentSpaceCast]
    rfl
  simpa only [hLap, hGrad] using hn t ht x hx hz

/-- Actual uniform scalar Laplacian and gradient-square convergence on every
fixed compact model set. A finite chart cover and all model coefficient bounds
are constructed in the proof; only joint smoothness and the original metric
jet convergence are inputs. -/
theorem eventually_compact_scalar_operator_error_le
    (R : SmoothRiemannianMetric I M)
    (G : ℕ → ℝ → SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {S : Set ℝ} (hS : IsCompact S) (hSd : UniqueDiffOn ℝ S)
    (hconv : ∀ K : Set M, IsCompact K → ∀ r : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ S, metricDerivNormSupOn K r (G n t) (g t) R < ε)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2,(g z.1).inner z.2⟩ : Bundle.TotalSpace
        (E →L[ℝ] E →L[ℝ] ℝ) (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (S ×ˢ univ))
    (v : ℝ → M → ℝ)
    (hv : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry v) (S ×ˢ univ))
    {C : Set M} (hC : IsCompact C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ∈ S, ∀ x ∈ C,
      |laplacian (LeviCivita (G n t)) (G n t) (v t) x -
        laplacian (LeviCivita (g t)) (g t) (v t) x| ≤ ε ∧
      |normGradSqFun (G n t) (v t) x - normGradSqFun (g t) (v t) x| ≤ ε := by
  classical
  have hrad (p : M) : ∃ r : ℝ, 0 < r ∧
      Metric.ball (extChartAt I p p) r ⊆ (extChartAt I p).target :=
    Metric.isOpen_iff.mp (isOpen_extChartAt_target p) _ (mem_extChartAt_target p)
  choose r hr hrt using hrad
  let Q (p : M) := Metric.closedBall (extChartAt I p p) (r p / 2)
  let V (p : M) := (chartAt H p).source ∩
    extChartAt I p ⁻¹' Metric.ball (extChartAt I p p) (r p / 2)
  have hQ (p : M) : IsCompact (Q p) := isCompact_closedBall _ _
  have hQt (p : M) : Q p ⊆ (extChartAt I p).target := by
    intro z hz
    apply hrt p
    have hh : dist z (extChartAt I p p) ≤ r p / 2 := hz
    exact (Metric.mem_ball.mpr (hh.trans_lt (by linarith [hr p])))
  have hVo (p : M) : IsOpen (V p) := isOpen_extChartAt_preimage p Metric.isOpen_ball
  have hself (p : M) : p ∈ V p :=
    ⟨mem_chart_source H p, Metric.mem_ball_self (half_pos (hr p))⟩
  obtain ⟨F,hF⟩ := hC.elim_finite_subcover V hVo (fun x _ => mem_iUnion.mpr ⟨x,hself x⟩)
  have hp : ∀ᶠ n in atTop, ∀ p ∈ F, ∀ t ∈ S,
      ∀ x ∈ (chartAt H p).source, extChartAt I p x ∈ Q p →
        |laplacian (LeviCivita (G n t)) (G n t) (v t) x -
          laplacian (LeviCivita (g t)) (g t) (v t) x| ≤ ε ∧
        |normGradSqFun (G n t) (v t) x - normGradSqFun (g t) (v t) x| ≤ ε := by
    rw [eventually_all_finset]
    intro p _
    exact eventually_scalar_operator_error_on_chart R G g hS hSd hconv hg v hv p (hQ p) (hQt p) hε
  filter_upwards [hp] with n hn
  intro t ht x hx
  obtain ⟨p,hp,hxp⟩ := mem_iUnion₂.mp (hF hx)
  exact hn p hp t ht x hxp.1 (Metric.ball_subset_closedBall hxp.2)

end RicciFlow.VolumeDichotomy
