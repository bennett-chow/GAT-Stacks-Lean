/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.LocalDistortion
import DifferentialGeometry.Geometry.Curvature.RicciRestriction
import DifferentialGeometry.Geometry.Operator.Restriction
import DifferentialGeometry.Geometry.Comparison.DistanceHessianLocal

/-!
# Metric locality on possibly noncompact manifolds

Ingredients for localizing Bamler I's heat barrier chain (Bamler, *Compactness theory of
super Ricci flows*, Lemma 9.19, gap G1) to a manifold that is neither compact nor complete.

- Ricci tensors and Laplacians at a point depend only on the metric near that point.
- Two metrics that agree on a ball of one of them have the same distance from the center
  below that radius. Only first exit is used; no completeness or global order is assumed.
- For a metric family with the Ricci flow equation on a closed slab and a Ricci bound on a
  reference set, the metrics are exponentially comparable there, and moving balls stay in a
  reference ball. These are the generic-family forms of `LocalDistortion`.
-/

noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Calculus
open scoped Topology ContDiff ENNReal

namespace RicciFlow.Geometry.LocalBarrier

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section Pointwise
variable [T2Space M]

/-- Two metrics that agree on an open set restrict to the same metric on it. -/
theorem restrictOpen_eq_of_inner_eqOn (g₁ g₂ : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) (heq : ∀ z ∈ U, g₁.inner z = g₂.inner z) :
    g₁.restrictOpen U = g₂.restrictOpen U := by
  apply SmoothRiemannianMetric.ext_inner
  intro y v w
  rw [SmoothRiemannianMetric.restrictOpen_inner, SmoothRiemannianMetric.restrictOpen_inner,
    heq y.val y.property]

/-- The Ricci tensor at a point depends only on the metric on a neighbourhood. -/
theorem ricciTensor_eq_of_inner_eqOn [I.Boundaryless]
    (g₁ g₂ : SmoothRiemannianMetric I M) {U : Set M} (hU : IsOpen U)
    (heq : ∀ z ∈ U, g₁.inner z = g₂.inner z) {x : M} (hx : x ∈ U) :
    ricciTensor g₁ x = ricciTensor g₂ x := by
  let V : TopologicalSpace.Opens M := ⟨U, hU⟩
  let xV : V := ⟨x, hx⟩
  have hres := restrictOpen_eq_of_inner_eqOn g₁ g₂ V heq
  have hD : ∀ u : TangentSpace I x, mfderiv I I (Subtype.val : V → M) xV u = u :=
    fun u => mfderiv_subtype_val_apply (I := I) V xV u
  ext v w
  have h₁ := ricciTensor_restrictOpen g₁ V xV v w
  have h₂ := ricciTensor_restrictOpen g₂ V xV v w
  rw [hD, hD] at h₁ h₂
  rw [← h₁, ← h₂, hres]

/-- The Laplacian at a point depends only on the metric on a neighbourhood. -/
theorem laplacian_eq_of_inner_eqOn [I.Boundaryless]
    (g₁ g₂ : SmoothRiemannianMetric I M) {U : Set M} (hU : IsOpen U)
    (heq : ∀ z ∈ U, g₁.inner z = g₂.inner z) {f : M → ℝ} {x : M} (hx : x ∈ U)
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f x) :
    laplacian (LeviCivita g₁) g₁ f x = laplacian (LeviCivita g₂) g₂ f x := by
  let V : TopologicalSpace.Opens M := ⟨U, hU⟩
  let xV : V := ⟨x, hx⟩
  have hres := restrictOpen_eq_of_inner_eqOn g₁ g₂ V heq
  have h₁ := laplacian_restrictOpen_of_contMDiffAt g₁ V (x := xV) hf
  have h₂ := laplacian_restrictOpen_of_contMDiffAt g₂ V (x := xV) hf
  rw [← h₁, ← h₂, hres]

end Pointwise

section Distance
variable [T2Space M]

/-- Distance locality by first exit. If `g ≤ h` on the `g`-ball of radius `R`, then below
`R` the `g`-distance from the center is at most the `h`-distance. No completeness,
connectedness or comparison outside the ball is assumed. -/
theorem riemannianEDistOf_le_of_local_le (g h : SmoothRiemannianMetric I M) (p : M) {R : ℝ}
    (hlocal : ∀ q, riemannianEDistOf g p q < ENNReal.ofReal R →
      ∀ v : TangentSpace I q, g.inner q v v ≤ h.inner q v v)
    {y : M} (hy : riemannianEDistOf h p y < ENNReal.ofReal R) :
    riemannianEDistOf g p y ≤ riemannianEDistOf h p y := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  by_contra hcon
  obtain ⟨c, hc₁, hc₂⟩ := exists_between (lt_min (not_le.mp hcon) hy)
  have hcR : c < ENNReal.ofReal R := hc₂.trans_le (min_le_right _ _)
  have hcg : c < riemannianEDistOf g p y := hc₂.trans_le (min_le_left _ _)
  have hcfin : c ≠ ⊤ := (hcR.trans_le le_top).ne
  have hR0 : 0 < R := ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hcR)
  have hcR' : c.toReal ≤ R := ENNReal.toReal_le_of_le_ofReal hR0.le hcR.le
  have hball := riemannianEDistOf_ball_subset_of_local_quad_centered g h p
    (R := c.toReal) one_pos (fun q hq v => by
      rw [one_mul]
      exact hlocal q (hq.trans_le (ENNReal.ofReal_le_ofReal hcR')) v)
  have hyc : riemannianEDistOf h p y < ENNReal.ofReal (c.toReal / Real.sqrt 1) := by
    rwa [Real.sqrt_one, div_one, ENNReal.ofReal_toReal hcfin]
  have hmem := hball hyc
  change riemannianEDistOf g p y < ENNReal.ofReal c.toReal at hmem
  rw [ENNReal.ofReal_toReal hcfin] at hmem
  exact (lt_asymm hmem hcg).elim

/-- Two metrics agreeing on the `g`-ball of radius `R` have the same distance from its center
at every point within `R` of it, for either metric. -/
theorem riemannianEDistOf_eq_of_local_eq (g h : SmoothRiemannianMetric I M) (p : M) {R : ℝ}
    (hlocal : ∀ q, riemannianEDistOf g p q < ENNReal.ofReal R → g.inner q = h.inner q)
    {y : M} (hy : riemannianEDistOf g p y < ENNReal.ofReal R ∨
      riemannianEDistOf h p y < ENNReal.ofReal R) :
    riemannianEDistOf g p y = riemannianEDistOf h p y := by
  have hgh : ∀ q, riemannianEDistOf g p q < ENNReal.ofReal R →
      ∀ v : TangentSpace I q, g.inner q v v ≤ h.inner q v v :=
    fun q hq v => by rw [hlocal q hq]
  have hhg : ∀ q, riemannianEDistOf h p q < ENNReal.ofReal R →
      ∀ v : TangentSpace I q, h.inner q v v ≤ g.inner q v v := by
    intro q hq v
    have hq' : riemannianEDistOf g p q < ENNReal.ofReal R :=
      (riemannianEDistOf_le_of_local_le g h p hgh hq).trans_lt hq
    rw [hlocal q hq']
  rcases hy with hy | hy
  · exact le_antisymm (riemannianEDistOf_le_of_local_le g h p hgh
      ((riemannianEDistOf_le_of_local_le h g p hhg hy).trans_lt hy))
      (riemannianEDistOf_le_of_local_le h g p hhg hy)
  · exact le_antisymm (riemannianEDistOf_le_of_local_le g h p hgh hy)
      (riemannianEDistOf_le_of_local_le h g p hhg
        ((riemannianEDistOf_le_of_local_le g h p hgh hy).trans_lt hy))

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Exponential distance comparison from a quadratic comparison on a ball of the first metric:
below the radius, `d_h ≤ √Q d_g`. -/
theorem riemannianEDistOf_le_sqrt_mul_of_local_quad (g h : SmoothRiemannianMetric I M) (p : M)
    {R Q : ℝ} (hQ : 1 ≤ Q)
    (hlocal : ∀ q, riemannianEDistOf g p q < ENNReal.ofReal R →
      ∀ v : TangentSpace I q, h.inner q v v ≤ Q * g.inner q v v)
    {y : M} (hy : riemannianEDistOf g p y < ENNReal.ofReal R) :
    riemannianEDistOf h p y ≤ ENNReal.ofReal (Real.sqrt Q) * riemannianEDistOf g p y := by
  have hQ0 : 0 < Q := one_pos.trans_le hQ
  have hsq : ENNReal.ofReal (Real.sqrt Q) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hQ0)).ne'
  have hkey : ∀ c, riemannianEDistOf g p y < c → c ≤ ENNReal.ofReal R →
      riemannianEDistOf h p y ≤ ENNReal.ofReal (Real.sqrt Q) * c := by
    intro c hc hcR
    obtain ⟨γ, h0, h1, hγ, hlen⟩ := exists_riemannianPathELength_lt g p y c hc
    have hγp : PiecewiseContMDiffOn I 1 γ 0 1 := .of_contMDiffOn hγ.contMDiffOn
    have hstay : ∀ s ∈ Ioo (0 : ℝ) 1, riemannianEDistOf g p (γ s) < ENNReal.ofReal R := by
      intro s hs
      have hd := riemannianEDistOf_le_riemannianPathELength g γ
        (hγp.mono_Icc le_rfl hs.1.le hs.2.le) hs.1.le
      rw [h0] at hd
      exact (hd.trans (riemannianPathELength_mono g γ le_rfl hs.2.le)).trans_lt
        (hlen.trans_le hcR)
    have hcmp := riemannianPathELength_le_of_quad h g hQ0 γ 0 1
      (fun s hs v => hlocal (γ s) (hstay s hs) v)
    have hdh : riemannianEDistOf h p y ≤ riemannianPathELength h γ 0 1 := by
      simpa only [h0, h1] using riemannianEDistOf_le_riemannianPathELength h γ hγp zero_le_one
    refine (hdh.trans hcmp).trans ?_
    gcongr
  have hdiv : riemannianEDistOf h p y / ENNReal.ofReal (Real.sqrt Q) ≤
      riemannianEDistOf g p y := by
    refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
    have hk := hkey _ (lt_min hc hy) (min_le_right _ _)
    rw [mul_comm] at hk
    exact (ENNReal.div_le_of_le_mul hk).trans (min_le_left _ _)
  rw [ENNReal.div_le_iff hsq ENNReal.ofReal_ne_top] at hdiv
  rwa [mul_comm] at hdiv

end Distance

section Family
variable [I.Boundaryless] [T2Space M]

/-- Generic-family metric comparison from the Ricci flow equation on a closed slab and a
quadratic Ricci bound on a fixed set. -/
theorem metric_inner_le_exp_of_local_ricci
    (g : ℝ → SmoothRiemannianMetric I M) {a b K s t : ℝ} {Ω : Set M}
    (hpde : ∀ r ∈ Icc a b, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivWithinAt (fun u => (g u).inner x v w) ((-2 : ℝ) * ricciTensor (g r) x v w)
        (Icc a b) r)
    (hRic : ∀ r ∈ Icc a b, ∀ x ∈ Ω, ∀ v : TangentSpace I x,
      |ricciTensor (g r) x v v| ≤ K * (g r).inner x v v)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) {x : M} (hx : x ∈ Ω) (v : TangentSpace I x) :
    (g s).inner x v v ≤ Real.exp (2 * K * |s - t|) * (g t).inner x v v := by
  apply inner_le_exp_mul_inner_of_abs_deriv_le g x v ?_ hs ht
  intro r hr
  refine ⟨_, hpde r hr x v v, ?_⟩
  rw [abs_mul, abs_neg, abs_two]
  have h := hRic r hr x hx v
  nlinarith

/-- Generic-family ball containment: moving balls of the shrunken radius stay inside the
reference ball on which the Ricci bound holds. -/
theorem ball_subset_of_local_ricci
    (g : ℝ → SmoothRiemannianMetric I M) {a b K t t₀ R : ℝ} (p : M)
    (hpde : ∀ r ∈ Icc a b, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivWithinAt (fun u => (g u).inner x v w) ((-2 : ℝ) * ricciTensor (g r) x v w)
        (Icc a b) r)
    (hRic : ∀ r ∈ Icc a b, ∀ x, riemannianEDistOf (g t₀) p x < ENNReal.ofReal R →
      ∀ v : TangentSpace I x, |ricciTensor (g r) x v v| ≤ K * (g r).inner x v v)
    (ht : t ∈ Icc a b) (ht₀ : t₀ ∈ Icc a b) :
    {x | riemannianEDistOf (g t) p x <
        ENNReal.ofReal (Real.exp (-(K * |t - t₀|)) * R)} ⊆
      {x | riemannianEDistOf (g t₀) p x < ENNReal.ofReal R} := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have hlocal : ∀ x, riemannianEDistOf (g t₀) p x < ENNReal.ofReal R →
      ∀ v : TangentSpace I x, (g t₀).inner x v v ≤
        Real.exp (2 * K * |t - t₀|) * (g t).inner x v v := by
    intro x hx v
    have h := metric_inner_le_exp_of_local_ricci g hpde
      (Ω := {x | riemannianEDistOf (g t₀) p x < ENNReal.ofReal R})
      (fun r hr y hy w => hRic r hr y hy w) ht₀ ht hx v
    rwa [abs_sub_comm] at h
  have hrad : R / Real.sqrt (Real.exp (2 * K * |t - t₀|)) = Real.exp (-(K * |t - t₀|)) * R := by
    rw [← Real.exp_half, show 2 * K * |t - t₀| / 2 = K * |t - t₀| by ring, div_eq_mul_inv,
      ← Real.exp_neg]
    ring
  simpa only [hrad] using riemannianEDistOf_ball_subset_of_local_quad_centered
    (g t₀) (g t) p (Real.exp_pos _) hlocal

end Family

end RicciFlow.Geometry.LocalBarrier
