/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WindowChartFlatEikonalBoundProof

/-! # (F-2b) the orbit direction in a flat chart, split (job J431)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 7131, 7137–7143. Target:
`WindowChartFlatOrbitDirectionStatement` (`WindowChartLevelFlatSegmentSplit.lean:137`).

`windowChartFlatOrbitDirection_of_children` proves the target over two chart children about the
explicit chart orbit `windowChartOrbit` (`o_s(z) = Φ(Ψ_{s eₐ}(Φ⁻¹ z))`):

* (O-1a) `WindowChartOrbitLocalStatement`: for `z` near `Φ b` and `|s| < δ` the orbit point lies
  in the chart slice over `Φ.source`, `o_s(z) ∈ B(Φ b, r)`, and `s ↦ o_s(z)` is `1`-Lipschitz;
* (O-1b) `WindowChartOrbitIsometryStatement`: if the orbit point of `b` at parameter `s` lies in
  the chart slice over `Φ.source`, then `‖o_s(z) - o_s(Φ b)‖ = ‖z - Φ b‖` for `z` near `Φ b`;

and two pieces proved here:

* (O-2) `euclideanOrbitDirection`: the Euclidean argument. Orbits are exact unit-speed lines
  (`f` is `1`-Lipschitz and increases at rate `1`; equality case `smul_eq_smul_of_norm_eq_abs`),
  so `df(z) e(z) = 1`; the isometry at `±s₀` gives `‖w ± s₀ (e z - e p)‖ = ‖w‖`, and the
  parallelogram law gives `e z = e p`;
* the glue (`zero`, `shift`, injectivity of the chart, a common radius over `a : Fin k`).

No second derivatives (`hessTensorAt` is not used).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.Geometry.Curvature
open Bamler Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology RealInnerProductSpace
universe u
namespace RicciFlow.Bamler.Structure

/-! ## (O-2) the Euclidean argument -/

/-- **Equality in the triangle inequality, Hilbert form.** If `‖a‖ = |s|`, `‖b‖ = |t|` and
`‖a - b‖ = |s - t|`, then `t a = s b`: `⟪a, b⟫ = s t`, so `‖t a - s b‖² = 0`. -/
theorem smul_eq_smul_of_norm_eq_abs {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a b : H} {s t : ℝ} (ha : ‖a‖ = |s|) (hb : ‖b‖ = |t|) (hab : ‖a - b‖ = |s - t|) :
    t • a = s • b := by
  have hin : ⟪a, b⟫ = s * t := by
    have h := norm_sub_sq_real a b
    rw [hab, ha, hb, sq_abs, sq_abs, sq_abs] at h
    linear_combination (1 / 2 : ℝ) * h
  have h0 : ‖t • a - s • b‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      hin, ha, hb, Real.norm_eq_abs, Real.norm_eq_abs]
    simp only [mul_pow, sq_abs]
    ring
  exact sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h0))

/-- **(O-2) the orbit direction, Euclidean form.** Let `f` be differentiable on `B(p, r)` with
`‖df‖ ≤ 1`, and `o : ℝ → H → H` an orbit family on `B(p, ε)`, `|s| < δ`: `o_s(z) ∈ B(p, r)`,
`o_0 = id`, `f(o_s z) = f z + s`, `s ↦ o_s(z)` `1`-Lipschitz, and each `o_s` preserves the
distance to `p` near `p`. Then `df(z) e = 1` on a smaller ball for one unit `e`. -/
theorem euclideanOrbitDirection {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → ℝ} {p : H} {r δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hεr : ε ≤ r)
    (hf : ∀ z ∈ Metric.ball p r, DifferentiableAt ℝ f z ∧ ‖fderiv ℝ f z‖ ≤ 1)
    (o : ℝ → H → H)
    (hball : ∀ z ∈ Metric.ball p ε, ∀ s, |s| < δ → o s z ∈ Metric.ball p r)
    (h0 : ∀ z ∈ Metric.ball p ε, o 0 z = z)
    (hshift : ∀ z ∈ Metric.ball p ε, ∀ s, |s| < δ → f (o s z) = f z + s)
    (hlip : ∀ z ∈ Metric.ball p ε, ∀ s s', |s| < δ → |s'| < δ → ‖o s z - o s' z‖ ≤ |s - s'|)
    (hiso : ∀ s, |s| < δ → ∃ ε' > 0, ∀ z ∈ Metric.ball p ε', ‖o s z - o s p‖ = ‖z - p‖) :
    ∃ r', 0 < r' ∧ r' ≤ r ∧ ∃ e : H, ‖e‖ = 1 ∧ ∀ z ∈ Metric.ball p r', fderiv ℝ f z e = 1 := by
  -- `f` is `1`-Lipschitz on the ball
  have hL : ∀ x ∈ Metric.ball p r, ∀ y ∈ Metric.ball p r, |f x - f y| ≤ ‖x - y‖ := by
    intro x hx y hy
    have := (convex_ball p r).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw => (hf w hw).1) (fun w hw => (hf w hw).2) hy hx
    rwa [one_mul, Real.norm_eq_abs] at this
  -- orbits realise distance
  have hexact : ∀ z ∈ Metric.ball p ε, ∀ s s', |s| < δ → |s'| < δ →
      ‖o s z - o s' z‖ = |s - s'| := by
    intro z hz s s' hs hs'
    refine le_antisymm (hlip z hz s s' hs hs') ?_
    have := hL _ (hball z hz s hs) _ (hball z hz s' hs')
    rwa [hshift z hz s hs, hshift z hz s' hs', add_sub_add_left_eq_sub] at this
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℝ, s₀ = δ / 2 := ⟨_, rfl⟩
  have hs₀p : 0 < s₀ := by rw [hs₀]; positivity
  have hs₀δ : |s₀| < δ := by rw [abs_of_pos hs₀p, hs₀]; linarith
  have hs₀δ' : |-s₀| < δ := by rwa [abs_neg]
  have hzδ : |(0 : ℝ)| < δ := by rwa [abs_zero]
  obtain ⟨e, he⟩ : ∃ e : H → H, ∀ z, e z = s₀⁻¹ • (o s₀ z - z) := ⟨_, fun _ => rfl⟩
  -- straight orbits
  have hstraight : ∀ z ∈ Metric.ball p ε, ∀ s, |s| < δ → o s z = z + s • e z := by
    intro z hz s hs
    have key := smul_eq_smul_of_norm_eq_abs (a := o s z - z) (b := o s₀ z - z) (s := s)
      (t := s₀)
      (by have := hexact z hz s 0 hs hzδ; rwa [h0 z hz, sub_zero] at this)
      (by have := hexact z hz s₀ 0 hs₀δ hzδ; rwa [h0 z hz, sub_zero] at this)
      (by rw [sub_sub_sub_cancel_right]; exact hexact z hz s s₀ hs hs₀δ)
    have hsz : o s z - z = s • e z := by
      rw [he, smul_smul, mul_comm, ← smul_smul, ← key, smul_smul, inv_mul_cancel₀ hs₀p.ne',
        one_smul]
    rw [← hsz, add_sub_cancel]
  -- the derivative in the orbit direction
  have hderiv : ∀ z ∈ Metric.ball p ε, fderiv ℝ f z (e z) = 1 := by
    intro z hz
    have hF : HasFDerivAt f (fderiv ℝ f z) z :=
      (hf z (Metric.ball_subset_ball hεr hz)).1.hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ => z + s • e z) (e z) 0 := by
      have := ((hasDerivAt_id' (0 : ℝ)).smul_const (e z)).const_add z
      rwa [one_smul] at this
    have h1 : HasDerivAt (fun s : ℝ => f (z + s • e z)) (fderiv ℝ f z (e z)) 0 :=
      hF.comp_hasDerivAt_of_eq (0 : ℝ) hline (by rw [zero_smul, add_zero])
    have h2 : HasDerivAt (fun s : ℝ => f (z + s • e z)) 1 0 := by
      have hc : HasDerivAt (fun s : ℝ => f z + s) 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add (f z)
      refine hc.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 hδ) hδ] with s hs
      rw [← hstraight z hz s (abs_lt.2 hs), hshift z hz s (abs_lt.2 hs)]
    exact h1.unique h2
  -- the direction is constant
  obtain ⟨ε₁, hε₁, hiso₁⟩ := hiso s₀ hs₀δ
  obtain ⟨ε₂, hε₂, hiso₂⟩ := hiso (-s₀) hs₀δ'
  have hpε : p ∈ Metric.ball p ε := Metric.mem_ball_self hε
  refine ⟨min r (min ε (min ε₁ ε₂)), lt_min (hε.trans_le hεr) (lt_min hε (lt_min hε₁ hε₂)),
    min_le_left _ _, e p, ?_, ?_⟩
  · have := hexact p hpε s₀ 0 hs₀δ hzδ
    rw [h0 p hpε, sub_zero, abs_of_pos hs₀p] at this
    rw [he, norm_smul, this, norm_inv, Real.norm_eq_abs, abs_of_pos hs₀p,
      inv_mul_cancel₀ hs₀p.ne']
  · intro z hz
    have hz' := Metric.mem_ball.1 hz
    have hzε : z ∈ Metric.ball p ε :=
      Metric.mem_ball.2 (hz'.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hz₁ : z ∈ Metric.ball p ε₁ := Metric.mem_ball.2 (hz'.trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    have hz₂ : z ∈ Metric.ball p ε₂ := Metric.mem_ball.2 (hz'.trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    have hez : e z = e p := by
      have a1 := hiso₁ z hz₁
      have a2 := hiso₂ z hz₂
      rw [hstraight z hzε s₀ hs₀δ, hstraight p hpε s₀ hs₀δ] at a1
      rw [hstraight z hzε (-s₀) hs₀δ', hstraight p hpε (-s₀) hs₀δ'] at a2
      have k1 : z + s₀ • e z - (p + s₀ • e p) = (z - p) + s₀ • (e z - e p) := by module
      have k2 : z + (-s₀) • e z - (p + (-s₀) • e p) = (z - p) - s₀ • (e z - e p) := by module
      rw [k1] at a1
      rw [k2] at a2
      have q1 := norm_add_sq_real (z - p) (s₀ • (e z - e p))
      have q2 := norm_sub_sq_real (z - p) (s₀ • (e z - e p))
      rw [a1] at q1
      rw [a2] at q2
      have hsq : ‖s₀ • (e z - e p)‖ ^ 2 = 0 := by linarith
      have hzero : s₀ • (e z - e p) = 0 := norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hsq)
      exact sub_eq_zero.1 ((smul_eq_zero.1 hzero).resolve_left hs₀p.ne')
    rw [← hez]
    exact hderiv z hzε

/-! ## The chart orbit -/

open Classical in
/-- **The orbit `o_s(z) = Φ(Ψ_{s eₐ}(Φ⁻¹ z))` in chart coordinates** at the chart time `τ`; it is
`z` when the orbit point is not in the chart slice (then it is never used). -/
def windowChartOrbit {I : Set ℝ} {F : MetricFlow.{u} I} {k : ℕ}
    (Ψ : ∀ t : I, EuclideanSpace ℝ (Fin k) → F.Slice t → F.Slice t)
    (c : F.RegularChart) {τ : ℝ} (hτ : τ ∈ c.times)
    (Φ : PartialDiffeomorph (𝓡 c.dim) 𝓘(ℝ, EuclideanSpace ℝ (Fin c.dim))
      c.Carrier (EuclideanSpace ℝ (Fin c.dim)) ∞) (a : Fin k) (s : ℝ)
    (z : EuclideanSpace ℝ (Fin c.dim)) : EuclideanSpace ℝ (Fin c.dim) :=
  if h : ∃ y : c.Carrier, c.toSpaceTime (y, ⟨τ, hτ⟩) =
      pastSliceActionPointGen Ψ (EuclideanSpace.single a s) (c.toSpaceTime (Φ.symm z, ⟨τ, hτ⟩))
  then Φ h.choose else z

/-- The chart orbit at a chart point of the orbit. -/
theorem windowChartOrbit_eq {I : Set ℝ} {F : MetricFlow.{u} I} {k : ℕ}
    (Ψ : ∀ t : I, EuclideanSpace ℝ (Fin k) → F.Slice t → F.Slice t)
    (c : F.RegularChart) {τ : ℝ} (hτ : τ ∈ c.times)
    (Φ : PartialDiffeomorph (𝓡 c.dim) 𝓘(ℝ, EuclideanSpace ℝ (Fin c.dim))
      c.Carrier (EuclideanSpace ℝ (Fin c.dim)) ∞) {a : Fin k} {s : ℝ}
    {z : EuclideanSpace ℝ (Fin c.dim)} {y : c.Carrier}
    (hy : c.toSpaceTime (y, ⟨τ, hτ⟩) =
      pastSliceActionPointGen Ψ (EuclideanSpace.single a s) (c.toSpaceTime (Φ.symm z, ⟨τ, hτ⟩))) :
    windowChartOrbit Ψ c hτ Φ a s z = Φ y := by
  have h : ∃ y : c.Carrier, c.toSpaceTime (y, ⟨τ, hτ⟩) =
      pastSliceActionPointGen Ψ (EuclideanSpace.single a s)
        (c.toSpaceTime (Φ.symm z, ⟨τ, hτ⟩)) := ⟨y, hy⟩
  unfold windowChartOrbit
  split_ifs
  exact congrArg Φ (congrArg Prod.fst (c.injective_toSpaceTime (h.choose_spec.trans hy.symm)))

/-! ## The two chart children -/

/-- **Child (O-1a): the chart orbit is local and `1`-Lipschitz** (Bamler III line 7131). In the
setting of (F-2b), for each `a` there are `δ, ε > 0`, `ε ≤ r`, such that for `z ∈ B(Φ b, ε)` and
`|s| < δ` the orbit point `Ψ_{s eₐ}(c(Φ⁻¹ z, τ))` is `c(y, τ)` with `y ∈ Φ.source`,
`o_s(z) ∈ B(Φ b, r)`, and `‖o_s(z) - o_{s'}(z)‖ ≤ |s - s'|` for `|s'| < δ`.

*TeX.* Line 7131 (the action of `ℝᵏ` on `ℛ_{<-1/2}`), lines 7137–7143.

*Why true.* `(s, z) ↦ Ψ_{s eₐ}(c(Φ⁻¹ z, τ))` is continuous at `(0, Φ b)` (`continuousOn`,
`c.isOpenEmbedding`, `Φ.symm` continuous on `Φ.target`; `c(x, τ) ∈ ℛ_{<-1/2}` since `τ` is an
open time `< -1/2`) and equals `c(b, τ)` there (`zero`). Let `U ∈ 𝓝 b` be the `c.localIsometry`
neighbourhood at `(τ, b)` and `W = interior U ∩ Φ.source ∩ Φ⁻¹ B(Φ b, r)`, open. The image
`c.toSpaceTime '' (W ×ˢ univ)` is open (`c.isOpenEmbedding.isOpenMap`), so for `|s| < δ`,
`z ∈ B(Φ b, ε)` the orbit point is `c(y, τ')` with `y ∈ W`, and `τ' = τ` (the action keeps the
time). Then `o_s(z) = Φ y` (`windowChartOrbit_eq`) and, for two parameters,
`‖Φ y - Φ y'‖ = d_{g(τ)}(y, y')` (Euclidean on `Φ.source`) `= d_τ(c.slice y, c.slice y')`
(`localIsometry`, `y, y' ∈ U`) `= d_τ(Ψ_{s eₐ} x, Ψ_{s' eₐ} x) ≤ |s - s'|` (`lipschitz`,
`‖s eₐ - s' eₐ‖ = |s - s'|`).
*Size.* 90–140. -/
def WindowChartOrbitLocalStatement : Prop :=
  ∀ {I : Set ℝ} (F : MetricFlow.{u} I) {k : ℕ} (u' : Fin k → F.SpaceTime → ℝ)
    (Ψ : ∀ t : I, EuclideanSpace ℝ (Fin k) → F.Slice t → F.Slice t),
    IsPastSpacetimeSplittingGen F u' Ψ →
    ∀ (c : F.RegularChart) (τ : ℝ) (hτ : τ ∈ c.times), τ ∈ c.openTimes → τ < -1 / 2 →
    ∀ (Φ : PartialDiffeomorph (𝓡 c.dim) 𝓘(ℝ, EuclideanSpace ℝ (Fin c.dim))
        c.Carrier (EuclideanSpace ℝ (Fin c.dim)) ∞) (b : c.Carrier) (r : ℝ),
      b ∈ Φ.source → 0 < r → Metric.ball (Φ b) r ⊆ Φ.target →
      (∀ y ∈ Φ.source, ∀ y' ∈ Φ.source,
        riemannianEDistOf (c.metric τ) y y' = edist (Φ y) (Φ y')) →
      ∀ a, ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧ ε ≤ r ∧ ∀ z ∈ Metric.ball (Φ b) ε, ∀ s, |s| < δ →
        (∃ y ∈ Φ.source, c.toSpaceTime (y, ⟨τ, hτ⟩) = pastSliceActionPointGen Ψ
          (EuclideanSpace.single a s) (c.toSpaceTime (Φ.symm z, ⟨τ, hτ⟩))) ∧
        windowChartOrbit Ψ c hτ Φ a s z ∈ Metric.ball (Φ b) r ∧
        ∀ s', |s'| < δ →
          ‖windowChartOrbit Ψ c hτ Φ a s z - windowChartOrbit Ψ c hτ Φ a s' z‖ ≤ |s - s'|

/-- **Child (O-1b): the chart orbit map is a local isometry** (Bamler III line 7131, the action
by isometries). In the setting of (F-2b), if the orbit point `Ψ_{s eₐ}(c(b, τ))` is `c(y₀, τ)`
with `y₀ ∈ Φ.source`, then `‖o_s(z) - o_s(Φ b)‖ = ‖z - Φ b‖` for `z` near `Φ b`.

*TeX.* Line 7131 (`Ψ_v` acts by isometries of the time slices).

*Why true.* `chart` at `c, v = s eₐ` gives `c'` and `f : c.Carrier → c'.Carrier` with
`c'(f x, τ) = Ψ_v(c(x, τ))` and `d_{g'(τ)}(f x, f x') = d_{g(τ)}(x, x')`. Let `U ∈ 𝓝 y₀`,
`U' ∈ 𝓝 (f b)` be the `localIsometry` neighbourhoods of `c` and `c'` at time `τ`. As in (O-1a)
(continuity of `x ↦ Ψ_v(c(x, τ))` at `b`, openness of `c.toSpaceTime '' ((interior U ∩
Φ.source) ×ˢ univ)` and of `c'.toSpaceTime '' (interior U' ×ˢ univ)`, injectivity of `c'`), for
`z` near `Φ b` and `x = Φ⁻¹ z` the orbit point is `c(y, τ)` with `y ∈ U ∩ Φ.source` and
`f x ∈ U'`. Then `‖o_s(z) - o_s(Φ b)‖ = d_{g(τ)}(y, y₀) = d_τ(c.slice y, c.slice y₀)
= d_τ(c'.slice (f x), c'.slice (f b)) = d_{g'(τ)}(f x, f b) = d_{g(τ)}(x, b) = ‖z - Φ b‖`
(`eq_slice_of_toSpaceTime_eq` for the slice points).
*Size.* 90–140. -/
def WindowChartOrbitIsometryStatement : Prop :=
  ∀ {I : Set ℝ} (F : MetricFlow.{u} I) {k : ℕ} (u' : Fin k → F.SpaceTime → ℝ)
    (Ψ : ∀ t : I, EuclideanSpace ℝ (Fin k) → F.Slice t → F.Slice t),
    IsPastSpacetimeSplittingGen F u' Ψ →
    ∀ (c : F.RegularChart) (τ : ℝ) (hτ : τ ∈ c.times), τ ∈ c.openTimes → τ < -1 / 2 →
    ∀ (Φ : PartialDiffeomorph (𝓡 c.dim) 𝓘(ℝ, EuclideanSpace ℝ (Fin c.dim))
        c.Carrier (EuclideanSpace ℝ (Fin c.dim)) ∞) (b : c.Carrier),
      b ∈ Φ.source →
      (∀ y ∈ Φ.source, ∀ y' ∈ Φ.source,
        riemannianEDistOf (c.metric τ) y y' = edist (Φ y) (Φ y')) →
      ∀ (a : Fin k) (s : ℝ),
        (∃ y ∈ Φ.source, c.toSpaceTime (y, ⟨τ, hτ⟩) = pastSliceActionPointGen Ψ
          (EuclideanSpace.single a s) (c.toSpaceTime (b, ⟨τ, hτ⟩))) →
        ∃ ε' > 0, ∀ z ∈ Metric.ball (Φ b) ε',
          ‖windowChartOrbit Ψ c hτ Φ a s z - windowChartOrbit Ψ c hτ Φ a s (Φ b)‖ = ‖z - Φ b‖

/-! ## The glue -/

/-- **(F-2b) over (O-1a), (O-1b)** (Bamler III lines 7131, 7137–7143). For each `a`, the chart
orbit `o = windowChartOrbit` satisfies the hypotheses of `euclideanOrbitDirection`: `o_0 = id`
(`zero`), `f_a ∘ o_s = f_a + s` (`shift`), the locality and Lipschitz bound (O-1a) and the
isometry (O-1b); a common radius is the least of the finitely many radii and `r`. -/
theorem windowChartFlatOrbitDirection_of_children
    (hloc : WindowChartOrbitLocalStatement.{u})
    (hiso : WindowChartOrbitIsometryStatement.{u}) :
    WindowChartFlatOrbitDirectionStatement.{u} := by
  intro I F k u' Ψ hS c τ hτ hτo hτneg _hflat Φ b r hb hr hball hdist hbd
  have hpast : ∀ x : c.Carrier, c.toSpaceTime (x, ⟨τ, hτ⟩) ∈ pastRegularPart F :=
    fun x => ⟨⟨c, hτo.2, ⟨(x, ⟨τ, hτ⟩), rfl⟩⟩, hτneg⟩
  have hinvb : Φ.symm (Φ b) = b := Φ.toPartialEquiv.left_inv hb
  have hdir : ∀ a : Fin k, ∃ r', 0 < r' ∧ r' ≤ r ∧ ∃ e : EuclideanSpace ℝ (Fin c.dim),
      ‖e‖ = 1 ∧ ∀ z ∈ Metric.ball (Φ b) r',
        fderiv ℝ (fun w => u' a (c.toSpaceTime (Φ.symm w, ⟨τ, hτ⟩))) z e = 1 := by
    intro a
    obtain ⟨δ, ε, hδ, hε, hεr, hO⟩ :=
      hloc F u' Ψ hS c τ hτ hτo hτneg Φ b r hb hr hball hdist a
    refine euclideanOrbitDirection (f := fun w => u' a (c.toSpaceTime (Φ.symm w, ⟨τ, hτ⟩)))
      hδ hε hεr (hbd a) (windowChartOrbit Ψ c hτ Φ a) (fun z hz s hs => (hO z hz s hs).2.1)
      ?_ ?_ (fun z hz s s' hs hs' => (hO z hz s hs).2.2 s' hs') ?_
    · intro z hz
      have hzt : z ∈ Φ.target := hball (Metric.ball_subset_ball hεr hz)
      have hy : c.toSpaceTime (Φ.symm z, ⟨τ, hτ⟩) = pastSliceActionPointGen Ψ
          (EuclideanSpace.single a 0) (c.toSpaceTime (Φ.symm z, ⟨τ, hτ⟩)) := by
        have h0v : EuclideanSpace.single a (0 : ℝ) = 0 := by simp
        rw [h0v]
        unfold pastSliceActionPointGen
        rw [hS.zero _ (hpast _)]
      rw [windowChartOrbit_eq Ψ c hτ Φ hy]
      exact Φ.toPartialEquiv.right_inv hzt
    · intro z hz s hs
      obtain ⟨⟨y, hyS, hy⟩, -, -⟩ := hO z hz s hs
      have hinv : Φ.symm (Φ y) = y := Φ.toPartialEquiv.left_inv hyS
      beta_reduce
      rw [windowChartOrbit_eq Ψ c hτ Φ hy, hinv, hy, hS.shift _ (hpast _)]
      simp
    · intro s hs
      obtain ⟨⟨y, hyS, hy⟩, -, -⟩ := hO (Φ b) (Metric.mem_ball_self hε) s hs
      rw [hinvb] at hy
      exact hiso F u' Ψ hS c τ hτ hτo hτneg Φ b hb hdist a s ⟨y, hyS, hy⟩
  choose g hg0 _hgr e he hfe using hdir
  set S : Finset ℝ := insert r (Finset.univ.image g) with hSdef
  have hSne : S.Nonempty := Finset.insert_nonempty _ _
  have hmem : S.min' hSne ∈ S := Finset.min'_mem S hSne
  have hpos : 0 < S.min' hSne := by
    rcases Finset.mem_insert.1 hmem with h | h
    · rw [h]; exact hr
    · obtain ⟨a, -, ha⟩ := Finset.mem_image.1 h
      rw [← ha]; exact hg0 a
  refine ⟨S.min' hSne, hpos, S.min'_le r (Finset.mem_insert_self _ _), fun a => ⟨e a, he a,
    fun z hz => hfe a z (Metric.ball_subset_ball ?_ hz)⟩⟩
  exact S.min'_le (g a) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem g (Finset.mem_univ a)))

/-- **(P-a-1) over (O-1a), (O-1b)**, with (F-2a) proved (`windowChartFlatEikonalBound`, J432). -/
theorem windowChartLevelFlatSegment_of_orbitChildren
    (hloc : WindowChartOrbitLocalStatement.{u}) (hiso : WindowChartOrbitIsometryStatement.{u}) :
    WindowChartLevelFlatSegmentStatement.{u} :=
  windowChartLevelFlatSegment_of_orbitDirection
    (windowChartFlatOrbitDirection_of_children hloc hiso)

end RicciFlow.Bamler.Structure
