/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketHeatTimeDerivative
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketHeatTensor
import RicciFlow.Geometry.Flow.RicciFlow.HeatGradientPairing
import RicciFlow.Geometry.Operator.Gradient.FamilyPairing
import DifferentialGeometry.Geometry.Operator.Laplacian.LocalTrace
import DifferentialGeometry.Geometry.Metric.Family.Continuity

/-! # The local caloric commutator of a shrinking potential

For a caloric potential H with Hess H+tau Ric=g/2, the operator
D_u=tau Delta u-<grad H,grad u> preserves genuine heat solutions locally.
On a shrinking tangent it is tau(partial_t-grad f). No global kernel
preservation or heat uniqueness on an incomplete regular part is inferred.
-/
noncomputable section
open Set Filter Bundle DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Geometry.Operator RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy
section Generic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private theorem local_gradient_pairing_evolution
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b t : ℝ} (hband : Ioo a b ⊆ D.regular) (ht : t ∈ Ioo a b)
    (h u : ℝ → M → ℝ)
    (hh : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry h) (Ioo a b ×ˢ univ))
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Ioo a b ×ˢ univ))
    (hheat_h : ∀ y, HasDerivAt (fun r => h r y) (sliceLaplacian S.base.metric t (h t) y) t)
    (hheat_u : ∀ y, HasDerivAt (fun r => u r y) (sliceLaplacian S.base.metric t (u t) y) t)
    (x : M) :
    deriv (fun r => (S.base.metric r).inner x (gradientFun (S.base.metric r) (h r) x)
      (gradientFun (S.base.metric r) (u r) x)) t -
      sliceLaplacian S.base.metric t (fun y => (S.base.metric t).inner y
        (gradientFun (S.base.metric t) (h t) y) (gradientFun (S.base.metric t) (u t) y)) x =
      -2*inner0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) (h t) x)
        (hessTensorAt (S.base.metric t) (u t) x) := by
  let g := S.base.metric
  let s := (a+t)/2
  let d := (t+b)/2
  have hs : a < s := by dsimp only [s]; linarith [ht.1]
  have hd : d < b := by dsimp only [d]; linarith [ht.2]
  have hlocal : Icc s d ⊆ D.regular := fun r hr => hband
    ⟨hs.trans_le hr.1,hr.2.trans_lt hd⟩
  have hsub : Ioo s d ⊆ Ioo a b := fun r hr =>
    ⟨hs.trans hr.1,hr.2.trans hd⟩
  have htime : t ∈ Ioo s d := by dsimp only [s,d]; constructor <;> linarith [ht.1,ht.2]
  have hg : MetricFamilyLocallySmoothOn g s d := .of_contMDiffOn
    (hS.smoothMetric.metricCLMSection_contMDiffOn Subset.rfl)
    ((D.regular_isOpen.prod isOpen_univ).mem_nhdsSet.2 (prod_mono hlocal subset_rfl))
  exact heat_gradient_pairing_evolution S hS hg (le_refl s) (le_refl d)
    (fun r hr => hband (hsub hr)) h u (hh.mono (prod_mono hsub subset_rfl))
    (hu.mono (prod_mono hsub subset_rfl)) htime hheat_h hheat_u x

omit [I.Boundaryless] [T2Space M] in
private theorem laplacian_scaled_sub (g : SmoothRiemannianMetric I M)
    (v p : M → ℝ) (hv : ContMDiff I 𝓘(ℝ) ∞ v) (hp : ContMDiff I 𝓘(ℝ) ∞ p)
    (a : ℝ) (x : M) :
    laplacian (LeviCivita g) g (fun y => a*v y-p y) x =
      a*laplacian (LeviCivita g) g v x-laplacian (LeviCivita g) g p x := by
  have hs : ContMDiff I 𝓘(ℝ) ∞ (fun y => a*v y) := contMDiff_const.mul hv
  have sub := laplacian_sub (LeviCivita g) g
    (hs.mdifferentiable (by simp)) (hp.mdifferentiable (by simp))
    ((gradientFun_contMDiffAt g (hs x)).mdifferentiableAt (by simp))
    ((gradientFun_contMDiffAt g (hp x)).mdifferentiableAt (by simp))
  have mul := laplacian_const_smul (LeviCivita g) g a
    (hv.mdifferentiable (by simp))
    ((gradientFun_contMDiffAt g (hv x)).mdifferentiableAt (by simp))
  exact sub.trans (congrArg (fun r : ℝ => r-laplacian (LeviCivita g) g p x) mul)

omit [I.Boundaryless] [T2Space M] in
private theorem gradient_affine_left (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (a c : ℝ) (x : M) (hf : MDifferentiableAt I 𝓘(ℝ) f x) :
    gradientFun g (fun y => c+a*f y) x = a • gradientFun g f x := by
  have ha : MDifferentiableAt I 𝓘(ℝ) (fun y => a*f y) x := mdifferentiableAt_const.mul hf
  rw [gradientFun_add g (f := fun _ : M => c) (h := fun y => a*f y)
    mdifferentiableAt_const ha,gradientFun_const,zero_add]
  exact gradientFun_const_smul g a hf

omit [I.Boundaryless] [T2Space M] in
private theorem age_heat_operator_eq (g : SmoothRiemannianMetric I M)
    (f h u : M → ℝ) (v τ : ℝ) (x : M)
    (hv : v = laplacian (LeviCivita g) g u x)
    (hh : gradientFun g h x = τ • gradientFun g f x) :
    τ*(v-g.inner x (gradientFun g f x) (gradientFun g u x)) =
      τ*laplacian (LeviCivita g) g u x-
        g.inner x (gradientFun g h x) (gradientFun g u x) := by
  rw [hv,hh]
  simp only [map_smul,smul_apply,smul_eq_mul]
  ring

/-- The actual local shrinking commutator is caloric. Its test and potential
need only joint smoothness on the displayed open band, and their genuine heat
equations there. The metric is the original Ricci-flow metric. -/
theorem closedTangent_caloric_soliton_heat_commutator
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b t : ℝ}
    (hband : Ioo a b ⊆ D.regular) (ht : t ∈ Ioo a b) (T : ℝ)
    (u h : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Ioo a b ×ˢ univ))
    (hh : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry h) (Ioo a b ×ˢ univ))
    (hheat_u : ∀ r ∈ Ioo a b, ∀ y,
      HasDerivAt (fun q => u q y) (sliceLaplacian S.base.metric r (u r) y) r)
    (hheat_h : ∀ r ∈ Ioo a b, ∀ y,
      HasDerivAt (fun q => h q y) (sliceLaplacian S.base.metric r (h r) y) r)
    (hsol : ∀ y, (T - t) • metricRicciAt (S.base.metric t) y +
      hessTensorAt (S.base.metric t) (h t) y = (1 / 2 : ℝ) • metricTensor0S (S.base.metric t) y)
    (x : M) :
    let g := S.base.metric
    let C (r : ℝ) (y : M) := (T-r)*sliceLaplacian g r (u r) y -
      (g r).inner y (gradientFun (g r) (h r) y) (gradientFun (g r) (u r) y)
    HasDerivAt (fun r => C r x) (sliceLaplacian g t (C t) x) t := by
  intro g C
  let V (r : ℝ) := sliceLaplacian g r (u r)
  let P (r : ℝ) (y : M) := (g r).inner y (gradientFun (g r) (h r) y)
    (gradientFun (g r) (u r) y)
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hm := hS.smoothMetric.metricCLMSection_contMDiffOn hband
  have hloc : LocallySmoothOn g (Ioo a b) := by
    intro z hz
    exact ⟨Ioo a b ×ˢ univ, (isOpen_Ioo.prod isOpen_univ).mem_nhds hz,
      (fun q => (g q.1).inner q.2), hm, fun _ _ _ => rfl⟩
  have hv : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry V) (Ioo a b ×ˢ univ) :=
    contMDiffOn_laplacian_of_joint_metric_within_normed g hm hu
  have hp : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry P) (Ioo a b ×ˢ univ) :=
    contMDiffOn_gradient_pairing_family g hloc hh hu
  have hvS : ContMDiff I 𝓘(ℝ) ∞ (V t) := hv.comp_contMDiff (f := fun y : M => (t,y))
    (contMDiff_const.prodMk contMDiff_id) (fun _ => ⟨ht,mem_univ _⟩)
  have hpS : ContMDiff I 𝓘(ℝ) ∞ (P t) := hp.comp_contMDiff (f := fun y : M => (t,y))
    (contMDiff_const.prodMk contMDiff_id) (fun _ => ⟨ht,mem_univ _⟩)
  have huS : ContMDiff I 𝓘(ℝ) ∞ (u t) := hu.comp_contMDiff (f := fun y : M => (t,y))
    (contMDiff_const.prodMk contMDiff_id) (fun _ => ⟨ht,mem_univ _⟩)
  have hpAt := (hp (t,x) ⟨ht,mem_univ x⟩).contMDiffAt
    ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht,mem_univ x⟩)
  have hpLine := hpAt.comp t (contMDiffAt_id.prodMk contMDiffAt_const)
  have hpTime : HasDerivAt (fun r => P r x) (deriv (fun r => P r x) t) t :=
    (hpLine.contDiffAt.differentiableAt (by simp)).hasDerivAt
  have hvTime := closedTangent_heat_test_laplacian_hasDerivAt S hS hband ht u hu hheat_u x
  change HasDerivAt (fun r => V r x)
    (sliceLaplacian g t (V t) x + 2*inner0S (g t) x 2 (metricRicciAt (g t) x)
      (hessTensorAt (g t) (u t) x)) t at hvTime
  have pair := local_gradient_pairing_evolution S hS hband ht h u hh hu
    (hheat_h t ht) (hheat_u t ht) x
  change deriv (fun r => P r x) t - sliceLaplacian g t (P t) x =
    -2*inner0S (g t) x 2 (hessTensorAt (g t) (h t) x)
      (hessTensorAt (g t) (u t) x) at pair
  have hd := (((hasDerivAt_id t).const_sub T).mul hvTime).sub hpTime
  apply hd.congr_deriv
  change -1*V t x+(T-t)*(sliceLaplacian g t (V t) x+
    2*inner0S (g t) x 2 (metricRicciAt (g t) x) (hessTensorAt (g t) (u t) x)) -
      deriv (fun r => P r x) t =
    laplacian (LeviCivita (g t)) (g t) (fun y => (T-t)*V t y-P t y) x
  rw [laplacian_scaled_sub (g t) (V t) (P t) hvS hpS (T-t) x]
  have contraction := congrArg (fun A => inner0S (g t) x 2 A
    (hessTensorAt (g t) (u t) x)) (hsol x)
  simp only [inner0S_add_left,inner0S_smul_left] at contraction
  have trace := lap_eq_hess_on (g t) isOpen_univ huS.contMDiffOn (mem_univ x)
  change V t x = inner0S (g t) x 2 (metricTensor0S (g t) x)
    (hessTensorAt (g t) (u t) x) at trace
  rw [← trace] at contraction
  simp only [sliceLaplacian] at pair ⊢
  linear_combination 2*contraction - pair

end Generic

open TopologicalSpace _root_.Bamler _root_.Bamler.MetricFlow _root_.Bamler.MetricFlowPair
open _root_.Bamler.MetricFlow.SmoothConvergence _root_.RicciFlow.Geometry
namespace ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- The actual original-chart soliton operator tau(partial_t-grad f)
preserves every genuine smooth heat test locally, with the same distinguished
potential and the same source Nash normalization. No kernel-preservation or
completeness premise is added. -/
theorem tangent_regular_chart_scalar_heat_commutator {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (hgood : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    {W : ℝ} (hW : Tendsto P.unitNashAnchor atTop (𝓝 W))
    {a b : ℝ} (hb : b ≤ 0)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    (V : Opens K.lim.Carrier) [SigmaCompactSpace V] {t : ℝ}
    (ht : t ∈ interior K.lim.times)
    (u : ℝ → V → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod (𝓡 K.lim.dim)) 𝓘(ℝ) ∞
      (Function.uncurry u) {z | z.1 ∈ interior K.lim.times})
    (hheat : ∀ r ∈ interior K.lim.times, ∀ y,
      HasDerivAt (fun q => u q y)
        (sliceLaplacian (fun q => (K.lim.metric q).restrictOpen V) r (u r) y) r)
    (x : V) :
    let A := restrictFamily P.poleRows (Ioo a b) none
    let hI : A.times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
    let v := pullFun K.lim id (nonterminalDensity hI A.conjugate)
    let g (r : ℝ) := (K.lim.metric r).restrictOpen V
    let f (r : ℝ) (y : V) := -Real.log (v (r,y.val)) -
      (Module.finrank ℝ E : ℝ)/2 * Real.log (4*Real.pi*(0-r))
    let C (r : ℝ) (y : V) := (0-r)*(deriv (fun q => u q y) r -
      (g r).inner y (gradientFun (g r) (f r) y) (gradientFun (g r) (u r) y))
    HasDerivAt (fun r => C r x) (sliceLaplacian g t (C t) x) t := by
  intro A hI v g f C
  let H (r : ℝ) (y : V) := ((Module.finrank ℝ E : ℝ)/2+W)*r+(0-r)*f r y
  let B (r : ℝ) (y : V) := (0-r)*sliceLaplacian g r (u r) y -
    (g r).inner y (gradientFun (g r) (H r) y) (gradientFun (g r) (u r) y)
  obtain ⟨l,r,hin,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (isOpen_interior.mem_nhds ht)
  let c := (l+t)/2
  let d := (t+r)/2
  have hlc : l < c := by dsimp only [c]; linarith [hin.1]
  have hdr : d < r := by dsimp only [d]; linarith [hin.2]
  have hinside : Icc c d ⊆ interior K.lim.times := fun q hq =>
    hsub ⟨hlc.trans_le hq.1,hq.2.trans_lt hdr⟩
  have htime : t ∈ Ioo c d := by dsimp only [c,d]; constructor <;> linarith [hin.1,hin.2]
  have hcd : c < d := htime.1.trans htime.2
  let S : SolutionOn (RealTimeInterval.closed c d hcd.le) := { base.metric := g }
  have hS : IsSolutionOn S := isSolutionOn_closed_of_isRicciFlowOn hcd
    ((K.lim.isRicciFlowOn.mono (hinside.trans interior_subset)).restrictOpen V)
  have hh := P.original_window_age_potential_joint_smooth hb htimes σ hσ K V W
  change ContMDiffOn (𝓘(ℝ).prod (𝓡 K.lim.dim)) 𝓘(ℝ) ∞
    (Function.uncurry H) {z | z.1 ∈ interior K.lim.times} at hh
  have restrictTime : Ioo c d ×ˢ (univ : Set V) ⊆ {z | z.1 ∈ interior K.lim.times} :=
    fun z hz => hinside (Ioo_subset_Icc_self hz.1)
  have heatH (q : ℝ) (hq : q ∈ Ioo c d) (y : V) :
      HasDerivAt (fun r => H r y) (sliceLaplacian g q (H q) y) q :=
    P.tangent_regular_chart_age_potential_caloric hε hgood hW hb htimes σ hσ K V
      (hinside (Ioo_subset_Icc_self hq)) y
  have tensor (y : V) : (0-t) • metricRicciAt (g t) y + hessTensorAt (g t) (H t) y =
      (1/2 : ℝ) • metricTensor0S (g t) y :=
    P.tangent_regular_chart_age_potential_tensor hε hgood hb htimes σ hσ K V ht y W
  have known : HasDerivAt (fun q => B q x) (sliceLaplacian g t (B t) x) t :=
    closedTangent_caloric_soliton_heat_commutator S hS Subset.rfl htime 0 u H
      (hu.mono restrictTime) (hh.mono restrictTime)
      (fun q hq => hheat q (hinside (Ioo_subset_Icc_self hq))) heatH tensor x
  have hgrad (q : ℝ) (hq : q ∈ interior K.lim.times) (y : V) :
      gradientFun (g q) (H q) y = (0-q) • gradientFun (g q) (f q) y := by
    obtain ⟨hf,_⟩ := P.tangent_regular_chart_gradient_soliton hε hgood hb htimes σ hσ K V hq
    change ContMDiff (𝓡 K.lim.dim) 𝓘(ℝ) ∞ (f q) at hf
    exact gradient_affine_left (g q) (f q) (0-q)
      (((Module.finrank ℝ E : ℝ)/2+W)*q) y (hf.mdifferentiableAt (by simp))
  have agree (q : ℝ) (hq : q ∈ interior K.lim.times) : C q = B q := by
    funext y
    have time := hheat q hq y
    change HasDerivAt (fun r => u r y) (sliceLaplacian g q (u q) y) q at time
    exact age_heat_operator_eq (I := 𝓡 K.lim.dim) (g q) (f q) (H q) (u q)
      (deriv (fun r => u r y) q) (0-q) y time.deriv (hgrad q hq y)
  have shifted : HasDerivAt (fun q => B q x) (sliceLaplacian g t (C t) x) t :=
    known.congr_deriv (congrArg (fun F : V → ℝ => sliceLaplacian g t F x) (agree t ht).symm)
  exact shifted.congr_of_eventuallyEq (Filter.Eventually.mono (isOpen_interior.mem_nhds ht)
    (fun q hq => congrFun (agree q hq) x))

end ClosedNoncollapsedLimitPresentation
end RicciFlow.VolumeDichotomy
