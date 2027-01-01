/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box218eClosure

/-! # ConeALE box #7: `Box218TangentFlowStatement` over named children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Theorem 2.18 (l.746–772), whose l.769
imports Theorem 2.16(e) (l.727–730); the proof of 2.18 (l.7649–7661) and the end of the proof of
2.16 (l.7644–7647, Claim 22.10 `Cl_lower_ptwise_K`, l.7650–7657 of the 2.16 proof).

The target `Box218TangentFlowStatement` (`Box218eClosure.lean`, frozen) is closed here over four
named children, following the route of the source:

1. `Box218TFExistsStatement`: tangent flows exist along a subsequence of any blow-up sequence,
   and can be taken fully defined, future continuous and `H_n`-concentrated (Bamler II,
   `𝔽`-compactness).
2. `Box218TFRicciFlatStatement`: under `𝒩_{x_∞} ≡ W`, such a tangent flow is Ricci flat on its
   regular part (l.7660–7661: `R` is locally bounded, so blow-ups have `R = 0`, hence `Ric = 0`).
3. `Box218TFStaticConeStatement`: a tangent flow that is Ricci flat on its regular part is a
   static cone for `t < 0` (Theorems 2.16 and 2.6).
4. `Box218TFSliceIsoStatement`: under `𝒩_{x_∞} ≡ W`, any static model space of the tangent flow
   is isometric to the pointed GH limit `X'` of the blown-up slice (Claim 22.10).

The glue (proved) passes the GH convergence to the subsequence
(`GC.MetricGeometry.PointedGHConverges.subsequence`), computes the times of the restriction to
`t < 0`, and transports the static cone model along the isometry of step 4
(`StaticConeModel.transport`), equipping `X'` with its Borel σ-algebra.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology Metric
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-! ## The children -/

/-- **Child 1 (existence of tangent flows along a subsequence).** For every point `y` of a
slice `𝒳_t` of a noncollapsed `𝔽`-limit and every sequence of scales `λ_j → ∞`, some
subsequence `λ_{g(j)}` produces a tangent flow `Q` of `𝒳` at `y` (journal Definition 6.22, with
the density condition of Remark 6.23) that is fully defined over `(-∞, 0]`, future continuous and
`H_n`-concentrated.
*Source:* Bamler II (journal), Theorems 7.4–7.6 (compactness of `𝔽^*_I(H)`, with a fully
defined, future continuous representative of the limit) and Definition 6.22; Bamler III,
Subsection 2.3 and l.559, l.681 ("every tangent flow has this property").
*Why true:* the rescaled pairs of the past of `y` lie in `𝔽^*_{(-T_k, 0]}(H_n)` with `T_k → ∞`
(`H_n`-concentration is scale invariant), so a subsequence `𝔽`-converges on compact
time-intervals to a pair in `𝔽^*_{(-∞,0]}(H_n)` that may be chosen fully defined and future
continuous; its slice at `0` is a point, since `Var(μ_0) = 0` and the conjugate flow has full
support. The density condition holds because `L.limit.times = (-T_∞, 0)` is an open interval
containing `t`. -/
def Box218TFExistsStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (t : L.limit.times) (y : L.flow.Slice t)
    (lam : ℕ → ℝ≥0) [hlam : ∀ j, NeZero (lam j)],
    Tendsto (fun j => (lam j : ℝ)) atTop atTop →
      ∃ g : ℕ → ℕ, StrictMono g ∧ ∃ Q : MetricFlowPair.{0} (Iic (0 : ℝ)),
        @IsTangentFlowAlong _ L.flow t y Q (lam ∘ g) (fun j => hlam (g j)) ∧
        Q.IsFullyDefinedOn (Iic 0) ∧ Q.flow.IsFutureContinuous ∧
        Q.flow.IsHConcentrated (bamlerHn n)

/-- **Child 2 (blow-ups of a constant-entropy limit are Ricci flat).** Under the hypothesis of
Theorem 2.18 (`𝒩_{x_∞}(τ) = W` on `(0, T_∞)`), every fully defined, future continuous,
`H_n`-concentrated tangent flow `Q` of `𝒳` at a point `y ∈ 𝒳_t` along scales `λ_k → ∞` is Ricci
flat on the regular part of its restriction to `t < 0` (the Ricci flow spacetime of Bamler II,
Theorem 9.12(a)).
*Source:* proof of Theorem 2.18, l.7654–7661 ("the scalar curvature on `ℛ_X` is locally bounded;
so blowups of `𝒳` have `R = 0` on the regular part and therefore, by the evolution equation for
`R`, we obtain that `Ric = 0`").
*Why true:* by self-similarity `R ≥ 0` on `ℛ`; the soliton identity `τ(R + |∇f|²) = f - W`
bounds `f`, hence `R` and `|∇f|`, on bounded subsets of time-slices (l.7655–7658). The blow-ups
at scale `λ_k` have `R ≤ C λ_k^{-2} → 0` near `y`, and the regular part of `Q` is a smooth limit
of them (Theorem 2.5), so `R ≡ 0` there; `∂_t R = ΔR + 2|Ric|²` then gives `Ric ≡ 0`. The
conclusion is closed under time limits within charts, so it does not depend on the choice of the
representative `Q` at a null set of times. -/
def Box218TFRicciFlatStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (W : ℝ),
    (∀ τ : ℝ, 0 < τ → ENNReal.ofReal τ < Tinf → L.limitNash τ = W) →
    ∀ (t : L.limit.times) (y : L.flow.Slice t) (lam : ℕ → ℝ≥0) [hlam : ∀ j, NeZero (lam j)],
      Tendsto (fun j => (lam j : ℝ)) atTop atTop →
      ∀ Q : MetricFlowPair.{0} (Iic (0 : ℝ)), @IsTangentFlowAlong _ L.flow t y Q lam hlam →
        Q.IsFullyDefinedOn (Iic 0) → Q.flow.IsFutureContinuous →
        Q.flow.IsHConcentrated (bamlerHn n) →
        ∀ (hconc : (Q.restrict (Iio_subset_Iic_self : Iio (0 : ℝ) ⊆ _)).flow.IsHConcentrated
            (bamlerHn n))
          (hI : (Q.restrict (Iio_subset_Iic_self : Iio (0 : ℝ) ⊆ _)).times.OrdConnected)
          (hIn : (Q.restrict (Iio_subset_Iic_self : Iio (0 : ℝ) ⊆ _)).times.Nontrivial),
          (hconc.regularPartSpacetime hI hIn).IsRicciFlat

/-- **Child 3 (Ricci-flat tangent flows are static cones).** A fully defined, future
continuous, `H_n`-concentrated tangent flow `Q` of a noncollapsed `𝔽`-limit at any point, along
scales `λ_k → ∞`, whose restriction to `t < 0` is Ricci flat on its regular part, is a static
cone for `t < 0` (journal Definition 3.46).
*Source:* Bamler III, Theorem 2.16 (l.711–735: Ricci flat on `ℛ` implies static), Theorem 2.6
(l.549–552, tangent flows are metric solitons; box #9), Addendum 2.7 (l.557–562: a tangent flow
is again a noncollapsed `𝔽`-limit with `T_∞ = ∞`, of constant Nash entropy;
`Box27TangentLimitStatement`), Theorem 2.18, last sentence (l.770: metric cone or `R > 0`).
*Why true:* realise `Q` on `(-∞, 0)` as the limit of a noncollapsed `𝔽`-limit setting; by
Theorem 2.16 it is static with model `(X'', d'')`, and by Theorems 2.6 and 2.18 its model space
is a metric cone or has `R > 0` on `ℛ_{X''}`; `R = 0` excludes the latter. Self-similarity of the
static flow under the cone dilations gives display (3.13), so it is a static cone. These
identify `Q` with the cone flow at almost every time; both
are future continuous and `H_n`-concentrated pairs of full support at `𝔽`-distance `0`, hence
flow-isometric at every time (Bamler II, uniqueness of future continuous representatives,
Section 5), so the static cone model is one of `Q` itself. -/
def Box218TFStaticConeStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (t : L.limit.times) (y : L.flow.Slice t)
    (lam : ℕ → ℝ≥0) [hlam : ∀ j, NeZero (lam j)],
    Tendsto (fun j => (lam j : ℝ)) atTop atTop →
    ∀ Q : MetricFlowPair.{0} (Iic (0 : ℝ)), @IsTangentFlowAlong _ L.flow t y Q lam hlam →
      Q.IsFullyDefinedOn (Iic 0) → Q.flow.IsFutureContinuous →
      Q.flow.IsHConcentrated (bamlerHn n) →
      ∀ (hconc : (Q.restrict (Iio_subset_Iic_self : Iio (0 : ℝ) ⊆ _)).flow.IsHConcentrated
          (bamlerHn n))
        (hI : (Q.restrict (Iio_subset_Iic_self : Iio (0 : ℝ) ⊆ _)).times.OrdConnected)
        (hIn : (Q.restrict (Iio_subset_Iic_self : Iio (0 : ℝ) ⊆ _)).times.Nontrivial),
        (hconc.regularPartSpacetime hI hIn).IsRicciFlat →
          (Q.restrict (Iio_subset_Iic_self : Iio (0 : ℝ) ⊆ _)).flow.IsStaticCone

/-- **Child 4 (Claim 22.10: the slices of the tangent flow are the tangent cone).** Under the
hypothesis of Theorem 2.18, let `Q` be a fully defined, future continuous, `H_n`-concentrated
tangent flow of `𝒳` at `y ∈ 𝒳_t` along `λ_k → ∞`, and let `(X', d', x')` be a complete proper
pointed Gromov–Hausdorff limit of `(𝒳_t, λ_k d_t, y)` along the same scales. Then the model space
of any static model of `Q` on `t < 0` is isometric to `X'`.
*Source:* Theorem 2.16(e), second sentence (l.728–729: the tangent flow is a static cone "whose
time-slices are isometric to `(X', d')`"), deduced at l.7644–7647 from Claim 22.10
(`Cl_lower_ptwise_K`), "which allows to deduce Gromov–Hausdorff convergence from
Gromov–`W_1`-convergence"; adapted to Theorem 2.18 at l.7659 (accounting for `∇f`).
*Why true:* the static model space is isometric to every slice `Q_s`, `s < 0`. The blow-ups of
`𝒳` at `(y, t)` converge to `Q`, so for almost every `s` the slices
`(𝒳_{t + s λ_k^{-2}}, λ_k d)` with the kernels `ν` converge to `Q_s` in the Gromov–`W_1` sense;
Claim 22.10's Gaussian lower bound for `K` upgrades this to pointed GH convergence. By
Theorem 2.18(a), `d_{t + sλ_k^{-2}} = |t + sλ_k^{-2}|^{1/2} d_X`, and the `X`-coordinate drift
along `∂_𝔱 - ∇f` over the time `|s| λ_k^{-2}` is `o(λ_k^{-1})` since `|∇f|` is locally bounded,
so these pointed spaces have the same GH limit as `(𝒳_t, λ_k d_t, y)`, namely `X'`. Complete
proper pointed GH limits are unique up to isometry. -/
def Box218TFSliceIsoStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (W : ℝ),
    (∀ τ : ℝ, 0 < τ → ENNReal.ofReal τ < Tinf → L.limitNash τ = W) →
    ∀ (t : L.limit.times) (y : L.flow.Slice t) (lam : ℕ → ℝ≥0) [hlam : ∀ j, NeZero (lam j)],
      Tendsto (fun j => (lam j : ℝ)) atTop atTop →
      ∀ (X' : Type) [MetricSpace X'] [CompleteSpace X'] [ProperSpace X'] (x' : X'),
        ConeALE.PointedGHConverges (X := fun j => ScaledMetric (lam j) (L.flow.Slice t))
          (fun _ => ScaledMetric.mk y) x' →
        ∀ Q : MetricFlowPair.{0} (Iic (0 : ℝ)), @IsTangentFlowAlong _ L.flow t y Q lam hlam →
          Q.IsFullyDefinedOn (Iic 0) → Q.flow.IsFutureContinuous →
          Q.flow.IsHConcentrated (bamlerHn n) →
          ∀ (X'' : Type) [MetricSpace X''] [MeasurableSpace X''] [BorelSpace X''],
            StaticModel (Q.restrict (Iio_subset_Iic_self : Iio (0 : ℝ) ⊆ _)).flow X'' →
              Nonempty (X'' ≃ᵢ X')

/-! ## Proved steps -/

/-- The restriction to `t < 0` of a pair fully defined on `(-∞, 0]` has times `(-∞, 0)`. -/
theorem restrict_Iio_times_of_fullyDefined {Q : MetricFlowPair.{0} (Iic (0 : ℝ))}
    (hfd : Q.IsFullyDefinedOn (Iic 0)) :
    (Q.restrict (Iio_subset_Iic_self : Iio (0 : ℝ) ⊆ _)).times = Iio 0 := by
  rw [restrict_times]
  exact inter_eq_left.mpr (Iio_subset_Iic_self.trans hfd)

/-- **`Box218TangentFlowStatement` over the four named children.** -/
theorem box218TangentFlow_of_children (hex : Box218TFExistsStatement)
    (hric : Box218TFRicciFlatStatement) (hcone : Box218TFStaticConeStatement)
    (hiso : Box218TFSliceIsoStatement) : Box218TangentFlowStatement := by
  intro n _ Y₀ τ₀ Tinf L W hW h1 y lam hlam hlim X' _ _ _ x' hGH
  obtain ⟨g, hg, Q, hQ, hfd, hfc, hconc⟩ := hex L ⟨-1, h1⟩ y lam hlim
  have hlimg : Tendsto (fun j => ((lam ∘ g) j : ℝ)) atTop atTop :=
    hlim.comp hg.tendsto_atTop
  have hGHg : ConeALE.PointedGHConverges
      (X := fun j => ScaledMetric (lam (g j)) (L.flow.Slice ⟨-1, h1⟩))
      (fun _ => ScaledMetric.mk y) x' :=
    GC.MetricGeometry.PointedGHConverges.subsequence hGH hg
  have htimes := restrict_Iio_times_of_fullyDefined hfd
  have hI : (Q.restrict (Iio_subset_Iic_self : Iio (0 : ℝ) ⊆ _)).times.OrdConnected := by
    rw [htimes]
    exact ordConnected_Iio
  have hIn : (Q.restrict (Iio_subset_Iic_self : Iio (0 : ℝ) ⊆ _)).times.Nontrivial := by
    rw [htimes]
    exact ⟨-1, by norm_num, -2, by norm_num, by norm_num⟩
  have hconc' : (Q.restrict (Iio_subset_Iic_self : Iio (0 : ℝ) ⊆ _)).flow.IsHConcentrated
      (bamlerHn n) :=
    hconc.restrict Q.flow inter_subset_right
  have hrf := @hric n _ Y₀ τ₀ Tinf L W hW ⟨-1, h1⟩ y (lam ∘ g) (fun j => hlam (g j)) hlimg Q hQ
    hfd hfc hconc hconc' hI hIn
  obtain ⟨_, X'', _, _, _, ⟨S⟩⟩ := @hcone n _ Y₀ τ₀ Tinf L ⟨-1, h1⟩ y (lam ∘ g)
    (fun j => hlam (g j)) hlimg Q hQ hfd hfc hconc hconc' hI hIn hrf
  obtain ⟨e⟩ := @hiso n _ Y₀ τ₀ Tinf L W hW ⟨-1, h1⟩ y (lam ∘ g) (fun j => hlam (g j)) hlimg
    X' _ _ _ x' hGHg Q hQ hfd hfc hconc X'' _ _ _ S.toStaticModel
  let _ : MeasurableSpace X' := borel X'
  have _ : BorelSpace X' := ⟨rfl⟩
  exact ⟨g, hg, Q, hQ, hfd, hfc, hconc, borel X', ⟨rfl⟩, ⟨S.transport e⟩⟩

end RicciFlow.Bamler.Structure
