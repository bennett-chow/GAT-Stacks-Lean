/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.Coarea.SelectedIntrinsicChartCover
import RicciFlow.Analysis.Manifold.Coarea.FiberChartOfAmbientChartEuclid
import RicciFlow.Analysis.Manifold.Coarea.FiberChartOfAmbientChartCapture
import RicciFlow.Geometry.Metric.MapDistance
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.FC39GRimPartialOfImm

/-! # A fiber chart from an almost isometric ambient chart

Child C4 of `SelectedFiberSliceChartStatement` (Bamler III, Lemma
`Lem_almost_eucl_slice_loc`, chart form). Let `ψ` be an ambient chart of the
four-manifold centered at a point `x` of a selected regular two-scalar fiber,
almost isometric on the ball of radius `ρ`, in which the transformed coordinates
`B (y - y(x))` have derivative within `θ ≤ 1/100` of a coisometry `L`. Then the
fiber has a chart centered at `x` on the parameter ball of radius `ρ/10`, covering
the intrinsic `ρ/20`-ball, with metric constants `P = Q = 2`, and with image in
`ψ(B(0, ρ))`. This is pure Riemannian geometry: no Ricci flow enters.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure RicciFlow.Analysis.Integration.Measure
open DifferentialGeometry.Geometry.Measure
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Analysis.Manifold.Coarea
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance {X : Type*} [TopologicalSpace X] (p : X → Prop) :
    MeasurableSpace {x : X // p x} := borel _
private local instance {X : Type*} [TopologicalSpace X] (p : X → Prop) :
    BorelSpace {x : X // p x} := ⟨rfl⟩

/-- A fiber chart from an almost isometric ambient chart in which the
transformed coordinates are `C¹`-close to a coisometry. -/
theorem RegularTimeTwoScalarFiber.exists_fiber_chart_of_ambient_chart
    {g : ℝ → SmoothRiemannianMetric I M} {f h : ℝ → M → ℝ}
    {w : ℝ → M → ℝ≥0∞} {T : ℝ} {L : ℝ≥0∞}
    (z : RegularTimeTwoScalarFiber (n := 2) g f h w T L)
    (x : {x : {x : M // f z.time x = z.first} // h z.time x.1 = z.second})
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (Lc : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (hLc : ∀ u, ‖ContinuousLinearMap.adjoint Lc u‖ = ‖u‖)
    (ψ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) I (EuclideanSpace ℝ (Fin 4)) M ∞)
    {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : θ ∈ Icc (0 : ℝ) (1 / 100))
    (hψ0 : ψ 0 = x.1.1) (hψsrc : Metric.ball 0 ρ ⊆ ψ.source)
    (hψmet : ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) ρ, ∀ e,
      (1 - θ) * ‖e‖ ^ 2 ≤ (g z.time).inner (ψ v)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) I ψ v e)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) I ψ v e) ∧
      (g z.time).inner (ψ v)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) I ψ v e)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) I ψ v e) ≤ (1 + θ) * ‖e‖ ^ 2)
    (hderiv : ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) ρ,
      ‖fderiv ℝ (fun v => WithLp.toLp 2 (fun i : Fin 2 =>
          B i 0 * (f z.time (ψ v) - z.first) + B i 1 * (h z.time (ψ v) - z.second))) v -
        Lc‖ ≤ θ) :
    let _ := regularLevelChartedSpace z.firstSmooth z.first z.firstRegular
    let _ := regularLevelIsManifold z.firstSmooth z.first z.firstRegular
    let gL := regularLevelMetric (g z.time) z.firstSmooth z.first z.firstRegular
    let hhL : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ) ∞
        (fun x : {x : M // f z.time x = z.first} => h z.time x.1) :=
      z.secondSmooth.comp
        (contMDiff_regularLevelInclusion z.firstSmooth z.first z.firstRegular)
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2))
        {x : {x : M // f z.time x = z.first} // h z.time x.1 = z.second} :=
      regularLevelChartedSpace hhL z.second z.secondRegular
    let _ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        {x : {x : M // f z.time x = z.first} // h z.time x.1 = z.second} :=
      regularLevelIsManifold hhL z.second z.secondRegular
    let gFiber : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        {x : {x : M // f z.time x = z.first} // h z.time x.1 = z.second} :=
      regularLevelMetric gL hhL z.second z.secondRegular
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
          {x : {x : M // f z.time x = z.first} // h z.time x.1 = z.second} ∞,
      Φ 0 = x ∧ Metric.ball 0 (2 * (ρ / 20)) ⊆ Φ.source ∧
      (∀ y : {x : {x : M // f z.time x = z.first} // h z.time x.1 = z.second},
        riemannianEDistOf gFiber x y < ENNReal.ofReal (ρ / 20) →
        ∃ v ∈ Metric.ball 0 (ρ / 20), Φ v = y) ∧
      (∀ v ∈ Metric.ball 0 (2 * (ρ / 20)), ∀ e, ‖e‖ ^ 2 ≤ 2 * gFiber.inner (Φ v)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) Φ v e)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) Φ v e)) ∧
      (∀ v ∈ Metric.ball 0 (2 * (ρ / 20)), ∀ e, gFiber.inner (Φ v)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) Φ v e)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) Φ v e) ≤ 2 * ‖e‖ ^ 2) ∧
      (∀ y ∈ Φ '' Metric.ball 0 (2 * (ρ / 20)), y.1.1 ∈ ψ '' Metric.ball 0 ρ) := by
  intro instFirstChart instFirstManifold gL hhL instSecondChart instSecondManifold gFiber
  let _ := instFirstChart
  let _ := instFirstManifold
  let _ := instSecondChart
  let _ := instSecondManifold
  obtain ⟨hθ0, hθ1⟩ := hθ
  have hx1 : f z.time x.1.1 = z.first := x.1.2
  have hx2 : h z.time x.1.1 = z.second := x.2
  let Fm : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 2) := fun v =>
    WithLp.toLp 2 (fun i : Fin 2 =>
      B i 0 * (f z.time (ψ v) - z.first) + B i 1 * (h z.time (ψ v) - z.second))
  have hFsmooth : ContDiffOn ℝ ∞ Fm (Metric.ball 0 ρ) := by
    have hf1 : ContDiffOn ℝ ∞ (fun v => f z.time (ψ v)) ψ.source :=
      contMDiffOn_iff_contDiffOn.mp (z.firstSmooth.comp_contMDiffOn ψ.contMDiffOn_toFun)
    have hh1 : ContDiffOn ℝ ∞ (fun v => h z.time (ψ v)) ψ.source :=
      contMDiffOn_iff_contDiffOn.mp (z.secondSmooth.comp_contMDiffOn ψ.contMDiffOn_toFun)
    refine contDiffOn_piLp' 2 fun i => ?_
    exact ((contDiffOn_const.mul (hf1.sub contDiffOn_const)).add
      (contDiffOn_const.mul (hh1.sub contDiffOn_const))).mono hψsrc
  have hFzero : ∀ v, f z.time (ψ v) = z.first → h z.time (ψ v) = z.second → Fm v = 0 := by
    intro v hv1 hv2
    ext i
    simp [Fm, hv1, hv2]
  have hF0 : Fm 0 = 0 := hFzero 0 (by rw [hψ0]; exact hx1) (by rw [hψ0]; exact hx2)
  obtain ⟨γ, hγ0, hγsmooth, hγinj, hγmem, hγbd, hγcover⟩ :=
    FiberChartEuclid.exists_graph_param hLc hρ ⟨hθ0, hθ1⟩ hFsmooth hF0 hderiv
  have hfib : ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (ρ / 10),
      f z.time (ψ (γ v)) = z.first ∧ h z.time (ψ (γ v)) = z.second := by
    intro v hv
    have hz := (hγmem v hv).2
    let d : Fin 2 → ℝ := ![f z.time (ψ (γ v)) - z.first, h z.time (ψ (γ v)) - z.second]
    have hBd : B.mulVec d = 0 := by
      ext i
      have hi := congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q i) hz
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      exact hi
    have hd := Matrix.eq_zero_of_mulVec_eq_zero hB hBd
    have hd0 := congrFun hd 0
    have hd1 := congrFun hd 1
    simp only [d, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at hd0 hd1
    exact ⟨by linarith, by linarith⟩
  have hi₁ := contMDiff_regularLevelInclusion z.firstSmooth z.first z.firstRegular
  have hi₂ := contMDiff_regularLevelInclusion hhL z.second z.secondRegular
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
    ⟨Metric.ball 0 (ρ / 10), Metric.isOpen_ball⟩
  have hγcd : ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (ρ / 10),
      ContDiffAt ℝ ∞ γ v := fun v hv =>
    hγsmooth.contDiffAt (Metric.isOpen_ball.mem_nhds hv)
  have hψγ : ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (ρ / 10),
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I ∞ (fun v => ψ (γ v)) v := by
    intro v hv
    have hψa : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) I ∞ ψ (γ v) :=
      ψ.contMDiffOn_toFun.contMDiffAt (ψ.open_source.mem_nhds (hψsrc (hγmem v hv).1))
    exact hψa.comp v (hγcd v hv).contMDiffAt
  let g0 : U → M := fun u => ψ (γ u)
  have hg0 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I ∞ g0 := fun u =>
    contMDiffAt_subtype_iff.mpr (hψγ u u.2)
  let G1 : U → {x : M // f z.time x = z.first} := fun u => ⟨g0 u, (hfib u u.2).1⟩
  have hG1 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ G1 :=
    DifferentialGeometry.Topology.Manifold.contMDiff_submersionFiberCorestrict (f z.time) z.first _
      g0 hg0 (fun u => (hfib u u.2).1)
  let G2 : U → {x : {x : M // f z.time x = z.first} // h z.time x.1 = z.second} :=
    fun u => ⟨G1 u, (hfib u u.2).2⟩
  have hG2 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ G2 :=
    DifferentialGeometry.Topology.Manifold.contMDiff_submersionFiberCorestrict
      (fun x : {x : M // f z.time x = z.first} => h z.time x.1) z.second _ G1 hG1
      (fun u => (hfib u u.2).2)
  classical
  let Φf : EuclideanSpace ℝ (Fin 2) →
      {x : {x : M // f z.time x = z.first} // h z.time x.1 = z.second} := fun v =>
    if hv : v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (ρ / 10) then G2 ⟨v, hv⟩ else x
  have hΦval : ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (ρ / 10),
      (Φf v).1.1 = ψ (γ v) := by
    intro v hv
    simp only [Φf, dite_eq_left hv]
    rfl
  have hΦsmooth : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      Φf (Metric.ball 0 (ρ / 10)) := by
    intro v hv
    have heq : (fun u : U => Φf u) = G2 := funext fun u => dite_eq_left u.2
    have h1 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        (fun u : U => Φf u) (⟨v, hv⟩ : U) := by
      rw [heq]
      exact hG2 _
    exact (contMDiffAt_subtype_iff.mp h1).contMDiffWithinAt
  -- the pulled-back fiber metric along `Φf`
  have hpull : ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (ρ / 10),
      ∀ e : EuclideanSpace ℝ (Fin 2),
      gFiber.inner (Φf v) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) Φf v e)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) Φf v e) =
      (g z.time).inner (ψ (γ v))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) I ψ (γ v) (fderiv ℝ γ v e))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) I ψ (γ v) (fderiv ℝ γ v e)) := by
    intro v hv e
    have hd1 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) Φf v :=
      (hΦsmooth.contMDiffAt (Metric.isOpen_ball.mem_nhds hv)).mdifferentiableAt (by decide)
    have hd2 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (Subtype.val : {x : {x : M // f z.time x = z.first} // h z.time x.1 = z.second} →
          {x : M // f z.time x = z.first}) (Φf v) :=
      (hi₂ (Φf v)).mdifferentiableAt (by decide)
    have hd3 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I
        (Subtype.val : {x : M // f z.time x = z.first} → M) (Φf v).1 :=
      (hi₁ (Φf v).1).mdifferentiableAt (by decide)
    have hψd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) I ψ (γ v) :=
      (ψ.contMDiffOn_toFun.contMDiffAt
        (ψ.open_source.mem_nhds (hψsrc (hγmem v hv).1))).mdifferentiableAt (by decide)
    have hγd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) γ v :=
      ((hγcd v hv).differentiableAt (by decide)).mdifferentiableAt
    have hc1 := mfderiv_comp_apply v hd2 hd1 e
    have hc2 := mfderiv_comp_apply_of_eq v hd3 (hd2.comp v hd1) rfl e
    have heq : (Subtype.val ∘ (Subtype.val ∘ Φf)) =ᶠ[nhds v] (ψ ∘ γ) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hv] with v' hv'
      exact hΦval v' hv'
    have hc3 := mfderiv_comp_apply v hψd hγd e
    have hchain : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I Subtype.val (Φf v).1
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Subtype.val (Φf v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) Φf v e)) =
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) I ψ (γ v) (fderiv ℝ γ v e) := by
      rw [← hc1, ← hc2]
      calc _ = mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I (ψ ∘ γ) v e := by
            rw [heq.mfderiv_eq]
            rfl
        _ = _ := by
            rw [hc3, mfderiv_eq_fderiv]
            rfl
    change (g z.time).inner (Φf v).1.1
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I Subtype.val (Φf v).1
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Subtype.val (Φf v)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) Φf v e)))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I Subtype.val (Φf v).1
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Subtype.val (Φf v)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) Φf v e))) = _
    rw [hchain, hΦval v hv]
  have hmet : ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (ρ / 10),
      ∀ e : EuclideanSpace ℝ (Fin 2),
      ‖e‖ ^ 2 ≤ 2 * gFiber.inner (Φf v) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) Φf v e)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) Φf v e) ∧
      gFiber.inner (Φf v) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) Φf v e)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) Φf v e) ≤
        2 * ‖e‖ ^ 2 := by
    intro v hv e
    rw [hpull v hv e]
    have hm := hψmet (γ v) (hγmem v hv).1 (fderiv ℝ γ v e)
    have hlo : (1 - θ) * ‖fderiv ℝ γ v e‖ ^ 2 ≤ (g z.time).inner (ψ (γ v))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) I ψ (γ v) (fderiv ℝ γ v e))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) I ψ (γ v) (fderiv ℝ γ v e)) := hm.1
    have hup : (g z.time).inner (ψ (γ v))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) I ψ (γ v) (fderiv ℝ γ v e))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) I ψ (γ v) (fderiv ℝ γ v e)) ≤
        (1 + θ) * ‖fderiv ℝ γ v e‖ ^ 2 := hm.2
    obtain ⟨hglo, hgup⟩ := hγbd v hv e
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hglo (by linarith : (0 : ℝ) ≤ 1 - θ),
        mul_le_mul_of_nonneg_right hθ1 (sq_nonneg ‖e‖)]
    · nlinarith [mul_le_mul_of_nonneg_left hgup (by linarith : (0 : ℝ) ≤ 1 + θ),
        mul_le_mul_of_nonneg_right hθ1 (sq_nonneg ‖e‖)]
  have hΦinj : InjOn Φf (Metric.ball 0 (ρ / 10)) := by
    intro v hv v' hv' hvv
    have h1 : ψ (γ v) = ψ (γ v') := by
      rw [← hΦval v hv, ← hΦval v' hv', hvv]
    exact hγinj hv hv' (ψ.toOpenPartialHomeomorph.injOn (hψsrc (hγmem v hv).1)
      (hψsrc (hγmem v' hv').1) h1)
  have hΦimm : ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (ρ / 10),
      Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) Φf v) := by
    intro v hv
    refine (injective_iff_map_eq_zero _).mpr fun e he => ?_
    have h1 := (hmet v hv e).1
    rw [he] at h1
    simp only [map_zero, mul_zero] at h1
    have h3 : @norm (EuclideanSpace ℝ (Fin 2)) _ e = 0 := by
      nlinarith [@norm_nonneg (EuclideanSpace ℝ (Fin 2)) _ e]
    exact norm_eq_zero.mp h3
  obtain ⟨φ, hφsrc, -, hφeq⟩ :=
    GC.GraphManifold.Assembly.FC39P0.exists_partialDiffeomorph_of_injOn_immersion_GRIM Φf
      Metric.isOpen_ball hΦsmooth hΦinj hΦimm rfl
  have hφfun : (φ : EuclideanSpace ℝ (Fin 2) →
      {x : {x : M // f z.time x = z.first} // h z.time x.1 = z.second}) = Φf := funext hφeq
  have hball : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * (ρ / 20)) =
      Metric.ball 0 (ρ / 10) := by
    congr 1
    ring
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (ρ / 20) ⊆ Metric.ball 0 (ρ / 10) :=
    Metric.ball_subset_ball (by linarith)
  refine ⟨φ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hφfun]
    have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Metric.ball 0 (ρ / 10) :=
      Metric.mem_ball_self (by linarith)
    apply Subtype.ext
    apply Subtype.ext
    rw [hΦval 0 h0, hγ0, hψ0]
  · rw [hφsrc, hball]
  · intro y hy
    have hd1 : riemannianEDistOf gL x.1 y.1 ≤ riemannianEDistOf gFiber x y :=
      RicciFlow.Geometry.Metric.riemannianEDistOf_map_le_of_inner_le gFiber gL
        (f := Subtype.val) (hi₂.of_le (by simp)) (fun _ _ => le_rfl) x y
    have hd2 : riemannianEDistOf (g z.time) x.1.1 y.1.1 ≤ riemannianEDistOf gL x.1 y.1 :=
      RicciFlow.Geometry.Metric.riemannianEDistOf_map_le_of_inner_le gL (g z.time)
        (f := Subtype.val) (hi₁.of_le (by simp)) (fun _ _ => le_rfl) x.1 y.1
    have hq : riemannianEDistOf (g z.time) (ψ 0) y.1.1 ≤ ENNReal.ofReal (ρ / 20) := by
      rw [hψ0]
      exact (hd2.trans hd1).trans hy.le
    have hlower : ∀ y' ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) (26 / 25 * (ρ / 20)),
        ∀ u : EuclideanSpace ℝ (Fin 4),
        ‖u‖ ^ 2 ≤ (101 / 100) ^ 2 * (g z.time).inner (ψ y')
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) I ψ y' u)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) I ψ y' u) := by
      intro y' hy' u
      have hy'' : y' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) ρ :=
        Metric.closedBall_subset_ball (by linarith) hy'
      have hlo : (1 - θ) * ‖u‖ ^ 2 ≤ (g z.time).inner (ψ y')
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) I ψ y' u)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) I ψ y' u) :=
        (hψmet y' hy'' u).1
      nlinarith [mul_le_mul_of_nonneg_right hθ1 (sq_nonneg ‖u‖), sq_nonneg ‖u‖]
    obtain ⟨w', hw', hψw⟩ := FiberChartCapture.exists_preimage_of_edist_le (g z.time) ψ
      (R := 26 / 25 * (ρ / 20)) (L := 101 / 100) (r := ρ / 20) (by linarith) (by norm_num)
      (by rw [lt_div_iff₀ (by norm_num)]; linarith)
      ((Metric.closedBall_subset_ball (by linarith)).trans hψsrc) hlower hq
    have hFw : Fm w' = 0 := hFzero w' (by rw [hψw]; exact y.1.2) (by rw [hψw]; exact y.2)
    obtain ⟨v, hv, hγv⟩ := hγcover w' hw' hFw
    refine ⟨v, hv, ?_⟩
    rw [hφfun]
    apply Subtype.ext
    apply Subtype.ext
    rw [hΦval v (hsub hv), hγv, hψw]
  · intro v hv e
    rw [hφfun]
    exact (hmet v (hball ▸ hv) e).1
  · intro v hv e
    rw [hφfun]
    exact (hmet v (hball ▸ hv) e).2
  · rintro y ⟨v, hv, rfl⟩
    rw [hball] at hv
    rw [hφfun, hΦval v hv]
    exact ⟨γ v, (hγmem v hv).1, rfl⟩

end RicciFlow.Analysis.Manifold.Coarea
