/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitFlatTranslationSliceGenSplit
import RicciFlow.Bamler.Structure.FlatIsometricActionMoveBoundClosed

/-! # (α3b′-Gen): the compact fiber of the window component in dimension `n`, split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7138–7144. Target: `CentredLimitWindowFiberCompactStatementGen' E n`
(`CentredLimitFlatTranslationSliceGenSplit.lean`). Port of the proved `n = 4`
`centredLimitWindowFiberCompact'` (`FlatIsometricActionMoveBoundClosed.lean`), which closes
(α3b′) over the six children of `centredLimitWindowFiberCompact'_of_children`
(`CentredLimitWindowFiberCompactChildren.lean`): (β0) flatness, (β1a) move bound, (β1b) fiber
chains, (β2a) link map, (β2b) link Lipschitz, (β3) compactness.

The statement does not involve the row bundle; the port is `4 ↦ n`, `Fin 2 ↦ Fin k`
(`k = n - 2`), and the window vocabulary `windowSliceComponent ↦ windowSliceComponentGen` etc.

* (β3) `FiberCompactOfLinkMapStatement` is dimension-free: reused, `fiberCompactOfLinkMap`.
* (β0-Gen) `WindowSliceFlatStatementGen n`: PROVED here (`windowSliceFlatGen`), port of
  `windowSliceFlat`.
* (β1a-Gen) `FlatIsometricActionMoveBoundStatementGen` (`ℝᵏ`-actions): PROVED here
  (`flatIsometricActionMoveBoundGen`) from the proved `ℝ²` bound `flatIsometricActionMoveBound`:
  restrict to the one-parameter groups `t ↦ Φ(·, t eₐ)` and sum, since the move
  `m_x(v) = d(x, Φ(x, v))` is subadditive and `Φ`-invariant.
* (β1b-Gen) `ShiftActionFiberChainStatementGen` (`ℝᵏ`): OPEN child, port of
  `shiftActionFiberChain` (`ShiftActionFiberChainProof.lean`, 234 lines, no `Fin 2` content).
* (β2a-Gen) `WindowFiberLinkMapStatementGen n`: OPEN child, port of `windowFiberLinkMap`
  (`WindowFiberLinkMapProof.lean`, 246 lines).
* (β2b-Gen) `WindowFiberLinkLipschitzStatementGen n`: OPEN child, port of
  `windowFiberLinkLipschitz` (`WindowFiberLinkLipschitzProof.lean`, 211 lines).

`centredLimitWindowFiberCompactGen'_of_children` closes the target over the three open
children.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection (hessTensorAt)
open DifferentialGeometry.Geometry.Operator (gradientFun)
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children in dimension `n` -/

/-- **Child (β0-Gen): the window slice is flat** (Bamler III line 7138; port of
`WindowSliceFlatStatement`, `4 ↦ n`). -/
def WindowSliceFlatStatementGen (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))]
    (R : MetricFlowPair.{u} (Iic (0 : ℝ))) {H : ℝ≥0}, R.flow.IsHConcentrated H →
    (∀ (c : R.flow.RegularChart) (s : ℝ), s ∈ c.times → s < -1 / 2 → c.dim = n →
      ∀ q, metricRm04At (c.metric s) q = 0) →
    ∀ (x₀ : SliceManifold R.flow (-5 / 8) n) (x : windowSliceComponentGen R.flow x₀),
      metricRm04At (windowSliceMetricGen R.flow x₀) x = 0

/-- **Child (β1a-Gen, generic): continuous isometric `ℝᵏ`-actions on flat manifolds move points
at most linearly** (port of `FlatIsometricActionMoveBoundStatement`, `Fin 2 ↦ Fin k`). -/
def FlatIsometricActionMoveBoundStatementGen : Prop :=
  ∀ (k d : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))] (M : Type u)
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] [T2Space M] (g : SmoothRiemannianMetric (𝓡 d) M),
    (∀ x, metricRm04At g x = 0) →
    ∀ Φ : M × EuclideanSpace ℝ (Fin k) → M, Continuous Φ → (∀ x, Φ (x, 0) = x) →
      (∀ x v w, Φ (Φ (x, v), w) = Φ (x, v + w)) →
      (∀ x x' v, riemannianEDistOf g (Φ (x, v)) (Φ (x', v)) = riemannianEDistOf g x x') →
    ∀ x₀ : M, ∃ A B : ℝ, ∀ x v, riemannianEDistOf g x₀ x ≠ ⊤ →
      riemannianEDistOf g x (Φ (x, v)) ≤
        ENNReal.ofReal ((A + B * (riemannianEDistOf g x₀ x).toReal) * ‖v‖)

/-- **Child (β1b-Gen, generic): fiber chains of bounded length** for `ℝᵏ`-actions (Bamler III
lines 7138–7144; port of `ShiftActionFiberChainStatement`, `Fin 2 ↦ Fin k`).

*Why true.* The `n = 4` proof `shiftActionFiberChain` (`ShiftActionFiberChainProof.lean`) never
uses `k = 2`: the projection `P z = Φ(z, -ȳ z)` is continuous, fixes the fiber, and is
`(1 + K)`-Lipschitz near the ball by `hiso`, `hlip` and the move bound; a `C¹` path of length
`< 2ρ + 1` and a Lebesgue number give the chain. `k = 0`: `ȳ ≡ 0`, `Φ(·, 0) = id`, the chain bound
for `F` locally `1`-Lipschitz on `M`. *Size.* 234-line verbatim port (`Fin 2 ↦ Fin k`). -/
def ShiftActionFiberChainStatementGen : Prop :=
  ∀ (k d : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))] (M : Type u)
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] [T2Space M] (g : SmoothRiemannianMetric (𝓡 d) M)
    (yS : Fin k → M → ℝ), (∀ a, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ (yS a)) →
    ∀ Φ : M × EuclideanSpace ℝ (Fin k) → M, Continuous Φ → (∀ x, Φ (x, 0) = x) →
      (∀ x v w, Φ (Φ (x, v), w) = Φ (x, v + w)) →
      (∀ x v, windowVecGen yS (Φ (x, v)) = windowVecGen yS x + v) →
      (∀ x x' v, riemannianEDistOf g (Φ (x, v)) (Φ (x', v)) = riemannianEDistOf g x x') →
      (∀ x x', edist (windowVecGen yS x) (windowVecGen yS x') ≤ riemannianEDistOf g x x') →
    ∀ (x₀ : M) (A B : ℝ), (∀ x v, riemannianEDistOf g x₀ x ≠ ⊤ →
      riemannianEDistOf g x (Φ (x, v)) ≤
        ENNReal.ofReal ((A + B * (riemannianEDistOf g x₀ x).toReal) * ‖v‖)) →
    ∀ r : ℝ, ∃ Rb : ℝ, ∀ (Y : Type u) (dY : Y → Y → ℝ≥0∞),
      (∀ a b c, dY a c ≤ dY a b + dY b c) → ∀ F : M → Y,
      (∀ z, windowVecGen yS z = 0 → ∃ U ∈ 𝓝 z, ∀ a ∈ U, ∀ b ∈ U, windowVecGen yS a = 0 →
        windowVecGen yS b = 0 → dY (F a) (F b) ≤ riemannianEDistOf g a b) →
      ∀ x x', windowVecGen yS x = 0 → windowVecGen yS x' = 0 →
        x ∈ closure (riemannianBallOf g x₀ r) → x' ∈ closure (riemannianBallOf g x₀ r) →
        dY (F x) (F x') ≤ ENNReal.ofReal Rb

/-- **Child (β2a-Gen): the link map of the fiber** in dimension `n` (Bamler III lines 7140–7143;
Bamler II 9.24; port of `WindowFiberLinkMapStatement`, `4 ↦ n`, `Fin 2 ↦ Fin (n - 2)`).

*Why true.* As at `n = 4` (`windowFiberLinkMap`, `WindowFiberLinkMapProof.lean`): `F` is the
choice of the forward clause; links are unique (worldlines of compatible charts, injectivity of
`c(·, -1/2)`), so `F '' fiber` is the set of the closure clause; finite distance because a
component of a manifold is path connected; reflection by openness of chart images and backward
uniqueness. The dimension enters only through `c'.dim = n` of the window charts. *Size.* 246-line
port (`Icc_subset_interior_of_link`, `link_unique` restated over `windowSlicePointsGen`; the
other helpers of `WindowFiberLinkMapProof` are dimension-free and reusable). -/
def WindowFiberLinkMapStatementGen (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))]
    (R : MetricFlowPair.{u} (Iic (0 : ℝ))) {H : ℝ≥0}, R.flow.IsHConcentrated H →
    ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier) (hc₀d : c₀.dim = n)
      (hc₀t : Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times)
      (c : R.flow.RegularChart) (q : c.Carrier) (hq : (-1 / 2 : ℝ) ∈ c.times)
      (yinf : Fin (n - 2) → c.Carrier → ℝ), c.dim = n → (-1 / 2 : ℝ) ∈ interior c.times →
    ∀ yS : Fin (n - 2) → windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t) →
        ℝ,
      (∀ a, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (yS a)) →
      (∀ x : windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t),
        windowVecGen yS x = 0 →
        ∃ q' : c.Carrier, q' ∈ connectedComponent q ∧ (∀ a, yinf a q' = 0) ∧
          WindowFiberLinkGen c hq q' (x : SliceManifold R.flow (-5 / 8) n)) →
      (∀ q' : c.Carrier, q' ∈ connectedComponent q → (∀ a, yinf a q' = 0) →
        q' ∈ closure {q'' : c.Carrier | ∃ x : windowSliceComponentGen R.flow
          (windowCentrePointGen c₀ q₀ hc₀d hc₀t), windowVecGen yS x = 0 ∧
            WindowFiberLinkGen c hq q'' (x : SliceManifold R.flow (-5 / 8) n)} →
        ∃ x : windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t),
          windowVecGen yS x = 0 ∧
            WindowFiberLinkGen c hq q' (x : SliceManifold R.flow (-5 / 8) n)) →
    ∃ F : windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t) → c.Carrier,
      (∀ x, windowVecGen yS x = 0 → F x ∈ connectedComponent q ∧ (∀ a, yinf a (F x) = 0) ∧
        WindowFiberLinkGen c hq (F x) (x : SliceManifold R.flow (-5 / 8) n) ∧
        riemannianEDistOf (c.metric (-1 / 2)) q (F x) ≠ ⊤) ∧
      (∀ (xs : ℕ → windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t)) x,
        (∀ m, windowVecGen yS (xs m) = 0) → windowVecGen yS x = 0 →
        Tendsto (fun m => F (xs m)) atTop (𝓝 (F x)) → Tendsto xs atTop (𝓝 x)) ∧
      ∀ q' : c.Carrier, q' ∈ connectedComponent q → (∀ a, yinf a q' = 0) →
        q' ∈ closure (F '' {x | windowVecGen yS x = 0}) → ∃ x, windowVecGen yS x = 0 ∧ F x = q'

/-- **Child (β2b-Gen): a link map is locally `1`-Lipschitz on the fiber** in dimension `n`
(Bamler III line 7138; Bamler II 9.24; port of `WindowFiberLinkLipschitzStatement`, `4 ↦ n`).

*Why true.* As at `n = 4` (`windowFiberLinkLipschitz`, `WindowFiberLinkLipschitzProof.lean`): the
link chart `c'` of a fiber point has dimension `n` (`SliceManifold.dim_eq_of_toSpaceTime_eq`), so
`hRm` on `[-5/8, -1/2)` gives `Ric = 0` and `c'.metric` is constant on `[-5/8, -1/2]`; short
`S`-paths are carried isometrically to `-1/2` and through the chart transition into
`c.Carrier`; restriction to the open window component only increases distances. No step uses
`n = 4` beyond the chart dimension. *Size.* 211-line port (`4 ↦ n` in the private `wfl_*`
helpers). -/
def WindowFiberLinkLipschitzStatementGen (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))]
    (R : MetricFlowPair.{u} (Iic (0 : ℝ))) {H : ℝ≥0}, R.flow.IsHConcentrated H →
    (∀ (c : R.flow.RegularChart) (s : ℝ), s ∈ c.times → s < -1 / 2 → c.dim = n →
      ∀ q, metricRm04At (c.metric s) q = 0) →
    ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier) (hc₀d : c₀.dim = n)
      (hc₀t : Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times)
      (c : R.flow.RegularChart) (hq : (-1 / 2 : ℝ) ∈ c.times), c.dim = n →
      (-1 / 2 : ℝ) ∈ interior c.times →
    ∀ yS : Fin (n - 2) → windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t) →
        ℝ,
    ∀ F : windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t) → c.Carrier,
      (∀ x, windowVecGen yS x = 0 →
        WindowFiberLinkGen c hq (F x) (x : SliceManifold R.flow (-5 / 8) n)) →
    ∀ x, windowVecGen yS x = 0 → ∃ U ∈ 𝓝 x, ∀ a ∈ U, ∀ b ∈ U, windowVecGen yS a = 0 →
      windowVecGen yS b = 0 →
      riemannianEDistOf (c.metric (-1 / 2)) (F a) (F b) ≤
        riemannianEDistOf (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t))
          a b

/-! ## (β0-Gen), proved -/

/-- **(β0-Gen) The window slice is flat** (port of `windowSliceFlat`). -/
theorem windowSliceFlatGen (n : ℕ) : WindowSliceFlatStatementGen.{u} n := by
  intro _ R H _ hRm x₀ x
  have hflat : metricRm04At (SliceManifold.metric R.flow (-5 / 8) n)
      (x : SliceManifold R.flow (-5 / 8) n) = 0 := by
    obtain ⟨c', b, h₁, hJ, hb⟩ := windowSliceComponentGen_subset R.flow x₀ x.2
    have ht := mem_openTimes_of_window c' hJ
    have hn : c'.dim = n := SliceManifold.dim_eq_of_toSpaceTime_eq
      (x : SliceManifold R.flow (-5 / 8) n) c' h₁ hb
    have hx : c'.toSliceManifold ht hn b = (x : SliceManifold R.flow (-5 / 8) n) :=
      SliceManifold.ext (Subtype.ext hb)
    have hf := c'.isLocalDiffeomorph_toSliceManifold ht hn
    let e := (hf b).mfderivToContinuousLinearEquiv (by simp)
    rw [← hx]
    ext v
    have key : metricRm04At (SliceManifold.metric R.flow (-5 / 8) n)
        (c'.toSliceManifold ht hn b)
        (fun i => mfderiv (𝓡 c'.dim) (𝓡 n) (c'.toSliceManifold ht hn) b (e.symm (v i))) = 0 := by
      have h := DifferentialGeometry.Geometry.Tensor.metricRm04At_localPullMetric
        (SliceManifold.metric R.flow (-5 / 8) n) (c'.toSliceManifold ht hn) hf b
        (fun i => e.symm (v i))
      rw [RegularChart.localPullMetric_sliceMetric, hRm c' (-5 / 8) h₁ (by norm_num) hn b] at h
      exact h.symm.trans rfl
    have hv : (fun i => mfderiv (𝓡 c'.dim) (𝓡 n) (c'.toSliceManifold ht hn) b (e.symm (v i))) =
        v := funext fun i => e.apply_symm_apply (v i)
    rw [hv] at key
    exact key.trans rfl
  ext v
  have hv : vec4 (v 0) (v 1) (v 2) (v 3) = v := by
    ext i
    fin_cases i <;> rfl
  have h := metricRm04StandardAt_restrictOpen (SliceManifold.metric R.flow (-5 / 8) n)
    (windowSliceComponentGen R.flow x₀) x (v 0) (v 1) (v 2) (v 3)
  rw [metricRm04StandardAt_apply, metricRm04StandardAt_apply, hv, hflat] at h
  exact h.trans rfl

/-! ## (β1a-Gen), proved from the `ℝ²` move bound -/

/-- **(β1a-Gen) The `ℝᵏ` move bound, proved** from the proved `ℝ²` bound
`flatIsometricActionMoveBound`. For each `a` the one-parameter group `Ψₐ(x, w) = Φ(x, w₀ eₐ)`
is a continuous isometric `ℝ²`-action, so `m_x(t eₐ) ≤ (Aₐ + Bₐ d(x₀, x)) |t|`. The move
`m_x(v) = d(x, Φ(x, v))` is `Φ`-invariant in `x` (`hiso`, `hadd`), hence subadditive in `v`, and
`v = ∑ₐ vₐ eₐ` gives the bound with `A = ∑ |Aₐ|`, `B = ∑ |Bₐ|`. -/
theorem flatIsometricActionMoveBoundGen : FlatIsometricActionMoveBoundStatementGen.{u} := by
  intro k d _ M _ _ _ _ g hflat Φ hΦ hΦ0 hadd hiso x₀
  let e : Fin k → EuclideanSpace ℝ (Fin k) := fun a => EuclideanSpace.basisFun (Fin k) ℝ a
  have hone : ∀ a, ∃ A B : ℝ, ∀ x (t : ℝ), riemannianEDistOf g x₀ x ≠ ⊤ →
      riemannianEDistOf g x (Φ (x, t • e a)) ≤
        ENNReal.ofReal ((A + B * (riemannianEDistOf g x₀ x).toReal) * |t|) := by
    intro a
    obtain ⟨A, B, h⟩ := flatIsometricActionMoveBound d M g hflat
      (fun p : M × EuclideanSpace ℝ (Fin 2) => Φ (p.1, p.2 0 • e a))
      (hΦ.comp (continuous_fst.prodMk
        (((PiLp.continuous_apply 2 _ 0).comp continuous_snd).smul continuous_const)))
      (fun x => by simp [hΦ0])
      (fun x v w => by simp only [PiLp.add_apply, add_smul, hadd])
      (fun x x' v => hiso x x' _) x₀
    refine ⟨A, B, fun x t hx => ?_⟩
    have := h x (EuclideanSpace.single 0 t) hx
    simpa using this
  choose A B hAB using hone
  refine ⟨∑ a, |A a|, ∑ a, |B a|, fun x v hx => ?_⟩
  set D := (riemannianEDistOf g x₀ x).toReal with hD
  have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
  -- the move is subadditive
  have hsub : ∀ u w, riemannianEDistOf g x (Φ (x, u + w)) ≤
      riemannianEDistOf g x (Φ (x, u)) + riemannianEDistOf g x (Φ (x, w)) := by
    intro u w
    calc riemannianEDistOf g x (Φ (x, u + w))
        ≤ riemannianEDistOf g x (Φ (x, u)) + riemannianEDistOf g (Φ (x, u)) (Φ (x, u + w)) :=
          riemannianEDistOf_triangle _ _ _ _
      _ = riemannianEDistOf g x (Φ (x, u)) + riemannianEDistOf g x (Φ (x, w)) := by
          rw [show Φ (x, u + w) = Φ (Φ (x, w), u) by rw [hadd, add_comm], hiso]
  have hsum := Finset.le_sum_of_subadditive (fun u => riemannianEDistOf g x (Φ (x, u)))
    (by simp [hΦ0, riemannianEDistOf_self]) hsub Finset.univ (fun a => v a • e a)
  have hv : ∑ a, v a • e a = v := (EuclideanSpace.basisFun (Fin k) ℝ).sum_repr v
  simp only [hv] at hsum
  refine hsum.trans ?_
  have hterm : ∀ a, riemannianEDistOf g x (Φ (x, v a • e a)) ≤
      ENNReal.ofReal ((|A a| + |B a| * D) * ‖v‖) := by
    intro a
    refine (hAB a x (v a) hx).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : |v a| ≤ ‖v‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v a
    have h2 : A a + B a * D ≤ |A a| + |B a| * D := by
      have := mul_le_mul_of_nonneg_right (le_abs_self (B a)) hD0
      linarith [le_abs_self (A a)]
    have h3 : 0 ≤ |A a| + |B a| * D := by positivity
    calc (A a + B a * D) * |v a| ≤ (|A a| + |B a| * D) * |v a| :=
          mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
      _ ≤ (|A a| + |B a| * D) * ‖v‖ := mul_le_mul_of_nonneg_left h1 h3
  calc ∑ a, riemannianEDistOf g x (Φ (x, v a • e a))
      ≤ ∑ a, ENNReal.ofReal ((|A a| + |B a| * D) * ‖v‖) := Finset.sum_le_sum fun a _ => hterm a
    _ = ENNReal.ofReal (∑ a, (|A a| + |B a| * D) * ‖v‖) :=
        (ENNReal.ofReal_sum_of_nonneg fun a _ => by positivity).symm
    _ = ENNReal.ofReal ((∑ a, |A a| + (∑ a, |B a|) * D) * ‖v‖) := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_mul]

/-! ## The assembly -/

/-- **(α3b′-Gen) over its three open children** (port of
`centredLimitWindowFiberCompact'_of_children`). The link map `F` of (β2a-Gen), locally
`1`-Lipschitz by (β2b-Gen); flatness (β0-Gen, proved) and the move bound (β1a-Gen, proved) feed
the chain bound (β1b-Gen) with `Y = c.Carrier`, `dY = d_c`; the generic (β3)
`fiberCompactOfLinkMap` concludes. -/
theorem centredLimitWindowFiberCompactGen'_of_children {n : ℕ}
    (hChain : ShiftActionFiberChainStatementGen.{u})
    (hLink : WindowFiberLinkMapStatementGen.{u} n)
    (hLip : WindowFiberLinkLipschitzStatementGen.{u} n) :
    CentredLimitWindowFiberCompactStatementGen'.{u} E n := by
  intro _ _ _ _ R H hH hRm c₀ q₀ hc₀d hc₀t c q hq yinf hcd hint hfib yS hsm _ _ Φ hΦ hΦ0 hadd
    hshift hiso hlip hfwd hback q' r
  obtain ⟨F, hF1, hF3, hF4⟩ :=
    hLink R hH c₀ q₀ hc₀d hc₀t c q hq yinf hcd hint yS hsm hfwd hback
  have hF2 := hLip R hH hRm c₀ q₀ hc₀d hc₀t c hq hcd hint yS F
    (fun x hx => (hF1 x hx).2.2.1)
  have hflat := windowSliceFlatGen n R hH hRm (windowCentrePointGen c₀ q₀ hc₀d hc₀t)
  have hcont : Continuous (windowVecGen yS) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => (hsm a).continuous)
  have hFb : IsClosed {x | windowVecGen yS x = 0} := isClosed_eq hcont continuous_const
  refine fiberCompactOfLinkMap n c.dim _ c.Carrier _ (c.metric (-1 / 2)) _ hFb
    {q'' | ∀ a, yinf a q'' = 0} (connectedComponent q) isClosed_connectedComponent q hfib F
    (fun x hx => ⟨(hF1 x hx).2.1, (hF1 x hx).1, (hF1 x hx).2.2.2⟩) hF3
    (fun z hz hzc hzcl => by
      obtain ⟨x, hx, hFx⟩ := hF4 z hzc hz hzcl
      exact ⟨x, hx, hFx⟩) (fun x₀ r₀ => ?_) q' r
  obtain ⟨A, B, hm⟩ := flatIsometricActionMoveBoundGen (n - 2) n _ _ hflat Φ hΦ hΦ0 hadd hiso x₀
  obtain ⟨Rb, hRb⟩ := hChain (n - 2) n _ _ yS hsm Φ hΦ hΦ0 hadd hshift hiso hlip x₀ A B hm r₀
  exact ⟨Rb, fun x hx x' hx' h1 h2 => hRb c.Carrier (riemannianEDistOf (c.metric (-1 / 2)))
    (riemannianEDistOf_triangle _) F hF2 x x' hx hx' h1 h2⟩

end RicciFlow.Bamler.Structure
