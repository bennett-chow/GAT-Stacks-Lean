/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.CompactScalarOperatorConvergence
import RicciFlow.VolumeDichotomy.CanonicalFixedToleranceWeak

/-! # Joint continuity of actual scalar operators on smooth metric families -/
noncomputable section
open Set Filter Function DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- Both spatial operators of a jointly smooth time-dependent scalar are
jointly continuous, with the actual Levi-Civita connection of the metric. -/
theorem joint_scalar_operators_continuousOn
    (g : ℝ → SmoothRiemannianMetric I M) {S : Set ℝ} (hSd : UniqueDiffOn ℝ S)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2,(g z.1).inner z.2⟩ : Bundle.TotalSpace
        (E →L[ℝ] E →L[ℝ] ℝ) (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (S ×ˢ univ))
    (v : ℝ → M → ℝ)
    (hv : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry v) (S ×ˢ univ)) :
    ContinuousOn (fun z : ℝ × M =>
      (laplacian (LeviCivita (g z.1)) (g z.1) (v z.1) z.2,
        normGradSqFun (g z.1) (v z.1) z.2)) (S ×ˢ univ) := by
  classical
  refine continuousOn_of_locally_continuousOn ?_
  intro z hz
  let p := z.2
  let U : Set (ℝ × M) := univ ×ˢ (chartAt H p).source
  refine ⟨U,isOpen_univ.prod (chartAt H p).open_source,⟨mem_univ _,mem_chart_source H p⟩,?_⟩
  let W := (extChartAt I p).target
  have hW : IsOpen W := isOpen_extChartAt_target p
  let f := fun t y => v t ((extChartAt I p).symm y)
  have hf : ContDiffOn ℝ ∞ (uncurry f) (S ×ˢ W) := scalar_in_chart_contDiffOn v hv p
  have h1 := DifferentialGeometry.Analysis.spatialFDeriv_contDiffOn hSd hW hf
  have h2 := DifferentialGeometry.Analysis.spatialFDeriv_contDiffOn hSd hW h1
  have hInv (i j : Fin (Module.finrank ℝ E)) : ContinuousOn
      (fun q : ℝ × E => chartInvGramOnE (g q.1) p i j q.2) (S ×ˢ W) := by
    simpa only [(isOpen_extChartAt_target (I := I) p).interior_eq] using
      chartInvGramOnE_continuousOn_of_contMDiffOn g hg p i j
  have hChr (i j k : Fin (Module.finrank ℝ E)) : ContinuousOn
      (fun q : ℝ × E => chartChristoffel (g q.1) p i j k q.2) (S ×ˢ W) := by
    simpa only [(isOpen_extChartAt_target (I := I) p).interior_eq] using
      chartChristoffelOnE_continuousOn_of_contMDiffOn g hg hSd p i j k
  let d := fun i (q : ℝ × E) => fderiv ℝ (f q.1) q.2 (chartModelBasis E i)
  let e := fun i j (q : ℝ × E) => fderiv ℝ (fderiv ℝ (f q.1)) q.2
    (chartModelBasis E i) (chartModelBasis E j)
  have hd (i) : ContinuousOn (d i) (S ×ˢ W) := h1.continuousOn.clm_apply continuousOn_const
  have he (i j) : ContinuousOn (e i j) (S ×ˢ W) :=
    (h2.continuousOn.clm_apply continuousOn_const).clm_apply continuousOn_const
  let L := fun q : ℝ × E => ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
    chartInvGramOnE (g q.1) p i j q.2 * (e i j q -
      ∑ k : Fin (Module.finrank ℝ E), chartChristoffel (g q.1) p i j k q.2 * d k q)
  let N := fun q : ℝ × E => ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
    chartInvGramOnE (g q.1) p i j q.2 * d j q * d i q
  have hL : ContinuousOn L (S ×ˢ W) :=
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      (hInv i j).mul ((he i j).sub
        (continuousOn_finsetSum _ fun k _ => (hChr i j k).mul (hd k)))
  have hN : ContinuousOn N (S ×ˢ W) :=
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      ((hInv i j).mul (hd j)).mul (hd i)
  let ψ := fun q : ℝ × M => (q.1,extChartAt I p q.2)
  have hψ : ContinuousOn ψ (S ×ˢ (chartAt H p).source) :=
    continuous_fst.continuousOn.prodMk
      ((continuousOn_extChartAt (I := I) p).comp continuous_snd.continuousOn
        (fun _ hq => by simpa only [extChartAt_source] using hq.2))
  have hmaps : MapsTo ψ (S ×ˢ (chartAt H p).source) (S ×ˢ W) := by
    intro q hq
    exact ⟨hq.1,(extChartAt I p).map_source (by simpa only [extChartAt_source] using hq.2)⟩
  have hlocal := (hL.prodMk hN).comp hψ hmaps
  have hEq : EqOn (fun q : ℝ × M =>
      (laplacian (LeviCivita (g q.1)) (g q.1) (v q.1) q.2,
        normGradSqFun (g q.1) (v q.1) q.2)) ((fun q => (L q,N q)) ∘ ψ)
      (S ×ˢ (chartAt H p).source) := by
    intro q hq
    have hsmooth : ContMDiff I 𝓘(ℝ) ∞ (v q.1) := contMDiffOn_univ.mp
      (hv.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ _ => ⟨hq.1,mem_univ _⟩))
    have hfC : ContDiffAt ℝ 2 (f q.1) (extChartAt I p q.2) := by
      have hs : ContDiffOn ℝ ∞ (f q.1) W := hf.comp
        (contDiffOn_const.prodMk contDiffOn_id) (fun _ hy => ⟨hq.1,hy⟩)
      exact (hs.contDiffAt (hW.mem_nhds (hmaps hq).2)).of_le (by simp)
    have hloc : f q.1 ∘ extChartAt I p =ᶠ[𝓝 q.2] v q.1 := by
      filter_upwards [(isOpen_extChartAt_source (I := I) p).mem_nhds
        (by simpa only [extChartAt_source] using hq.2)] with y hy
      exact congrArg (v q.1) ((extChartAt I p).left_inv hy)
    have hcomp := hsmooth.contMDiffAt.congr_of_eventuallyEq hloc
    have hLap := laplacian_congr_of_eventuallyEq (LeviCivita (g q.1)) (g q.1)
      hcomp hsmooth.contMDiffAt hloc
    have hGrad : normGradSqFun (g q.1) (f q.1 ∘ extChartAt I p) q.2 =
        normGradSqFun (g q.1) (v q.1) q.2 := by
      unfold normGradSqFun gradFun
      rw [hloc.mfderiv_eq]
      simp only [tangentSpaceCast]
      rfl
    change (laplacian (LeviCivita (g q.1)) (g q.1) (v q.1) q.2,
      normGradSqFun (g q.1) (v q.1) q.2) = (L (ψ q),N (ψ q))
    rw [← hLap,← hGrad,laplacian_comp_extChartAt (g q.1) p hq.2 hfC,
      normGradSqFun_comp_extChartAt (g q.1) p hq.2
        (by simpa only [(isOpen_extChartAt_target (I := I) p).interior_eq] using (hmaps hq).2)]
  exact (hlocal.congr hEq).mono (fun q hq => ⟨hq.1.1,hq.2.2⟩)

end RicciFlow.VolumeDichotomy
