/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevNoExpansionCurvPastWideProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevAnchorRadiusFloorProof
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.MetricCompleteness

/-! # (PW-R) of `Cl_x_pp_no_expansion` over a slab curvature bound

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Claim `Cl_x_pp_no_expansion`, lines
7240–7290.

The target is `WeakBckwdsDevNoExpansionCurvPastWideRadiusStatement` (PW-R,
`WeakBckwdsDevNoExpansionCurvPastWideProof.lean`). It is reduced to one child:

* **(PW-S)** `WeakBckwdsDevNoExpansionCurvPastWideSlabStatement`: for every `ϱ` there is `A₀`
  such that for `A ≥ A₀` and far points `x'ᵢ`, some `K` bounds `|Rm|` on
  `B_{Tᵢ}(x'ᵢ, 2ϱ) × [Tᵢ - 101, Tᵢ]`, eventually along `L.subsequence`. This is the
  pseudolocality step of the source (from an early slice where the limit is a flat ball).

The reduction `weakBckwdsDevNoExpansionCurvPastWideRadius_of_slab` is the time transfer of
`weakBckwdsDevAnchorRadiusFloor`, extended from ages `< 1` to ages `≤ 100`: with
`K' = max K 1` and `L = exp(n² K' 101)`, the metrics satisfy `g_{Tᵢ} ≤ L² g_{Tᵢ - a}` on
`B̄_{Tᵢ}(z, ϱ)` for `a ∈ [0, 100]`, so `B̄_{Tᵢ - a}(z, ρ) ⊆ B̄_{Tᵢ}(z, ϱ) ⊆ B_{Tᵢ}(x'ᵢ, 2ϱ)` for
`ρ < ϱ / L`; with `ρ ≤ 1/K'` every time of the carrier within `ρ²` of `Tᵢ - a` lies in
`[Tᵢ - 101, Tᵢ]`, where `|Rm| ≤ K' ≤ ρ⁻²`. So `ρ` is an admissible curvature radius at
`(z, Tᵢ - a)` once the windows exceed `102`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child (PW-S): a curvature bound on the past slab of radius `2ϱ`** (Bamler III,
lines 7270–7290). For a row-maximal cone limit `L` and every radius `ϱ` there is `A₀` such that
for `A ≥ A₀` and far points `x'ᵢ` some `K` has: eventually in `k`, `|Rm| ≤ K` on
`B_{Tᵢ}(x'ᵢ, 2ϱ) × [Tᵢ - 101, Tᵢ]` (`i = L.subsequence k`).

*Why true (route).* The far points' kernels give `z'∞` at distance `≳ A` from the axis of the
static flat cone; for `A ≥ A₀(A')` the ball `B(z'∞, A')` is Euclidean and relatively compact in
`ℛ` at an early slice `t₀ ∈ [-103, -102]`; pseudolocality (Perelman) bounds `|Rm|` on
`P(z'ᵢ, Tᵢ + t₀; ε A'/2, (ε A'/2)²)`, and the kernel concentration
(Bamler HK, Cor. on `P*`-neighbourhoods) puts `B_{Tᵢ}(x'ᵢ, 2ϱ) × [Tᵢ - 101, Tᵢ]` inside it once
`A' ≥ A'(ϱ)` (the source's "after possibly increasing `A'`"). The source even gets
`|Rm| → 0`; only a uniform bound is asked here.

*Refute note.* Static flat rows: `|Rm| = 0`, `K = 0`. -/
def WeakBckwdsDevNoExpansionCurvPastWideSlabStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (_h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ ϱ : ℝ,
  ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) (t i) A (x' i) ∧ ∀ j, y i j (X i).time (x' i) = 0) →
    ∃ K : ℝ, ∀ᶠ k in atTop,
      ∀ s ∈ Icc ((X (L.subsequence k)).time - 101) (X (L.subsequence k)).time,
      ∀ z : (X (L.subsequence k)).data.M,
        weakBckwdsDevDist (X (L.subsequence k)) (X (L.subsequence k)).time
          (x' (L.subsequence k)) z < 2 * ϱ →
        weakBckwdsDevRmNorm (X (L.subsequence k)) s z ≤ K

/-- **(PW-R) over (PW-S)**: the time transfer of a slab curvature bound to a curvature-radius
floor at ages in `[σ, 100]` (indeed in `[0, 100]`). -/
theorem weakBckwdsDevNoExpansionCurvPastWideRadius_of_slab
    (hslab : WeakBckwdsDevNoExpansionCurvPastWideSlabStatement.{u} E) :
    WeakBckwdsDevNoExpansionCurvPastWideRadiusStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL ϱ
  obtain ⟨A₀, hA₀⟩ := hslab n hdim h2n Y X D ε y U ψ hrows t ht L hL ϱ
  refine ⟨A₀, fun A hA R x' hx' σ hσ ξ hξ hD => ?_⟩
  obtain ⟨K, hK⟩ := hA₀ A hA R x' hx'
  rcases le_or_gt ϱ 0 with hϱ | hϱ
  · refine ⟨1, one_pos, Eventually.of_forall fun j a _ z hz => ?_⟩
    exact absurd hz (not_lt.2 (hϱ.trans ENNReal.toReal_nonneg))
  set K' : ℝ := max K 1 with hK'
  have hK'1 : 1 ≤ K' := le_max_right _ _
  have hK'0 : 0 < K' := by linarith
  set N : ℝ := (Module.finrank ℝ E : ℝ) ^ 2 with hN
  have hN0 : 0 ≤ N := by positivity
  set Lc : ℝ := Real.exp (N * K' * 101) with hLc
  have hLc0 : 0 < Lc := Real.exp_pos _
  set ρ : ℝ := min (1 / K') (ϱ / (2 * Lc)) with hρ
  have hρ0 : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρ1 : ρ ≤ 1 / K' := min_le_left _ _
  have hρL : ρ < ϱ / Lc := (min_le_right _ _).trans_lt
    ((div_lt_div_iff_of_pos_left hϱ (by positivity) hLc0).2 (by linarith))
  have hρle1 : ρ ≤ 1 := hρ1.trans ((div_le_one hK'0).2 hK'1)
  have hρsq : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ0.le hρle1
  have hρK : K' ≤ ρ⁻¹ ^ 2 := by
    have h1 : K' ≤ ρ⁻¹ := (le_inv_comm₀ hρ0 hK'0).1 (by rwa [one_div] at hρ1)
    have h2 : ρ⁻¹ ≤ ρ⁻¹ ^ 2 := by
      have : 1 ≤ ρ⁻¹ := (one_le_inv₀ hρ0).2 hρle1
      nlinarith
    linarith
  refine ⟨ρ, hρ0, ?_⟩
  have hσ' : Tendsto (fun j => L.subsequence (ξ j)) atTop atTop :=
    (L.strictMono.comp hξ).tendsto_atTop
  filter_upwards [hξ.tendsto_atTop.eventually hK,
    hσ'.eventually (hrows.window_tendsto.eventually_ge_atTop 102)] with j hKj hDj
  set i := L.subsequence (ξ j) with hi
  set Zr := weakBckwdsDevSlabRows hrows L hξ hD j with hZr
  intro a ha z hz
  have hZT : Zr.T = (X i).time := rfl
  have hks := hrows.kernel_start i
  have hT : Zr.T ∈ Zr.D.carrier :=
    show (X i).time ∈ Icc (X i).kernelStart (X i).time from ⟨by linarith, le_rfl⟩
  have hs : Zr.T - a ∈ Zr.D.carrier :=
    show (X i).time - a ∈ Icc (X i).kernelStart (X i).time from
      ⟨by linarith [ha.2], by linarith [ha.1, hσ.1]⟩
  have hcar : Icc (Zr.T - a) Zr.T ⊆ Zr.D.carrier := Zr.interval.out hs hT
  have hregular : Ioo (Zr.T - a) Zr.T ⊆ Zr.D.regular :=
    ((isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans hcar)).trans Zr.regular
  -- distances: the closed `g_T`-ball of radius `ϱ` about `z` lies in `B_T(x', 2ϱ)`
  have hdist : ∀ w ∈ riemannianClosedBallOf (Zr.S.base.metric Zr.T) z ϱ,
      weakBckwdsDevDist (X i) (X i).time (x' i) w < 2 * ϱ := by
    intro w hw
    have hw' : riemannianEDistOf ((X i).data.S.base.metric (X i).time) z w ≤
        ENNReal.ofReal ϱ := hw
    have h1 : riemannianEDistOf ((X i).data.S.base.metric (X i).time) (x' i) z ≤
        ENNReal.ofReal (weakBckwdsDevDist (X i) (X i).time (x' i) z) :=
      (ENNReal.le_ofReal_iff_toReal_le
        (DifferentialGeometry.Geometry.riemannianEDistOf_ne_top_of_preconnected _ _ _)
        ENNReal.toReal_nonneg).mpr le_rfl
    have h2 := (riemannianEDistOf_triangle ((X i).data.S.base.metric (X i).time) (x' i) z
      w).trans (add_le_add h1 hw')
    rw [← ENNReal.ofReal_add (show 0 ≤ weakBckwdsDevDist (X i) (X i).time (x' i) z from
      ENNReal.toReal_nonneg) hϱ.le] at h2
    have h3 := ENNReal.toReal_le_of_le_ofReal
      (add_nonneg ENNReal.toReal_nonneg hϱ.le) h2
    have : (riemannianEDistOf ((X i).data.S.base.metric (X i).time) (x' i) z).toReal < ϱ := hz
    exact h3.trans_lt (by linarith)
  -- the metric comparison `g_T ≤ L² g_{T - a}` on that ball
  have hmetric : ∀ w ∈ riemannianClosedBallOf (Zr.S.base.metric Zr.T) z ϱ,
      ∀ v : TangentSpace 𝓘(ℝ, E) w,
        (Zr.S.base.metric Zr.T).inner w v v ≤
          Lc ^ 2 * (Zr.S.base.metric (Zr.T - a)).inner w v v := by
    intro w hw v
    have hb : ∀ r ∈ Icc (Zr.T - a) Zr.T,
        normSq0S (Zr.S.base.metric r) w 4 (Zr.S.base.rm04 r w) ≤ K' ^ 2 := by
      intro r hr
      have hq : weakBckwdsDevRmNorm (X i) r w ≤ K :=
        hKj r ⟨by linarith [hr.1, ha.2, hZT], hr.2⟩ w (hdist w hw)
      have hsq := Real.sq_sqrt (normSq0S_nonneg (Zr.S.base.metric r) w 4 (Zr.S.base.rm04 r w))
      have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hq.trans (le_max_left K 1)) 2
      change Real.sqrt (normSq0S (Zr.S.base.metric r) w 4 (Zr.S.base.rm04 r w)) ^ 2 ≤ K' ^ 2
        at hpow
      linarith
    have hm := (metric_inner_exp_bounds_of_curvature_bound Zr.S Zr.isSolutionOn hcar hregular w
      hb ⟨by linarith [ha.1, hσ.1], le_rfl⟩ ⟨le_rfl, by linarith [ha.1, hσ.1]⟩ v).2
    have habs : |Zr.T - (Zr.T - a)| = a := by
      rw [show Zr.T - (Zr.T - a) = a by ring, abs_of_nonneg (by linarith [ha.1, hσ.1])]
    rw [Real.sqrt_sq hK'0.le, habs] at hm
    have he : Real.exp (2 * (Module.finrank ℝ E : ℝ) ^ 2 * K' * a) ≤ Lc ^ 2 := by
      rw [hLc, ← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      rw [← hN]
      push_cast
      have : N * K' * a ≤ N * K' * 101 :=
        mul_le_mul_of_nonneg_left (by linarith [ha.2]) (by positivity)
      linarith
    exact hm.trans (mul_le_mul_of_nonneg_right he (metric_inner_self_nonneg _ w v))
  have hballs := weakBckwdsDevAnchorRadiusFloor_ballCapture (Zr.S.base.metric Zr.T)
    (Zr.S.base.metric (Zr.T - a)) z hϱ hLc0 hρL
    (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf
      (Zr.S.base.metric Zr.T) z ϱ).isCompact hmetric
  -- `ρ` is an admissible curvature radius at `(z, T - a)`
  have hrad : IsCurvatureRadius Zr.S z (Zr.T - a) ρ := by
    refine ⟨hρ0, fun s hsD hst w hw => ?_⟩
    have hsD' : s ∈ Icc (X i).kernelStart (X i).time := hsD
    have hst' := (abs_le.1 hst).1
    have hwT := hballs (show w ∈ riemannianClosedBallOf (Zr.S.base.metric (Zr.T - a)) z ρ
      from hw.le)
    have hst'' : -(ρ ^ 2) ≤ s - ((X i).time - a) := hst'
    have hq : weakBckwdsDevRmNorm (X i) s w ≤ K :=
      hKj s ⟨by linarith [ha.2], hsD'.2⟩ w (hdist w hwT)
    exact hq.trans ((le_max_left K 1).trans hρK)
  exact (hrad.le_radius : _)

/-- **(a1-R) over (PW-S)**: (PW-R) at `ϱ = 10`. -/
theorem weakBckwdsDevNoExpansionCurvPastRadius_of_slab
    (hslab : WeakBckwdsDevNoExpansionCurvPastWideSlabStatement.{u} E) :
    WeakBckwdsDevNoExpansionCurvPastRadiusStatement.{u} E :=
  weakBckwdsDevNoExpansionCurvPastRadius_of_wideRadius
    (weakBckwdsDevNoExpansionCurvPastWideRadius_of_slab hslab)

/-- **(IG-PW) over (PW-S) and (PW-P).** -/
theorem weakBckwdsDevNoExpansionCurvPastWide_of_slab_widePotential
    (hslab : WeakBckwdsDevNoExpansionCurvPastWideSlabStatement.{u} E)
    (hpot : WeakBckwdsDevNoExpansionCurvPastWidePotentialStatement.{u} E) :
    WeakBckwdsDevNoExpansionCurvPastWideStatement.{u} E :=
  weakBckwdsDevNoExpansionCurvPastWide_of_children
    (weakBckwdsDevNoExpansionCurvPastWideRadius_of_slab hslab) hpot

end RicciFlow.Bamler.Structure
