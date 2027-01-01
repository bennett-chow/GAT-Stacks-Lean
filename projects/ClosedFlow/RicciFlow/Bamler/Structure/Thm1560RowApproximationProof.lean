/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560LimitGaussianProof
import RicciFlow.Bamler.MetricFlow.MeasureConvergenceWithin

/-! # The row approximation of the limit kernel, over three source children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_limit_HK_bound`
(l.4650–4660). The frozen children `Thm1560RowApproximationStatement` and
`Thm1560RowApproximationPStarStatement` (`Thm1560LimitGaussianProof.lean`) are split along the
three sources of the proof. Row points converge to a limit point in the sense of journal
Definition 6.10 (`Correspondence.PointConvergesWithin`) inside the correspondence `C` of the
limit-row slab limit; `limitRowFamilyPoint z a` is the family with `z` at the limit and `a k`
on row `k`, and `LimitRowPointConverges C z a` is that convergence (with `J = ∅`, as in
`IsLimitRowSlabLimit`).

* `Thm1560RegularKernelApproxStatement` (**child**, Bamler II, Theorem 9.31 on `ℛ`, with the
  kernel convergence of Theorem 9.12(f)): row points `aₖ → z ∈ ℛ`, and for every `x ∈ ℛ`
  with `𝔱x < 𝔱z` row points `bₖ → x`, `𝔱bₖ ≤ 𝔱aₖ`, with `Kₖ(aₖ; bₖ) → K(z; x)`.
* `Thm1560KernelTransportLiminfStatement` (**child**, `Thm_ConvImpliesStrict` and lower
  semicontinuity of `d_{W₁}`): for `aₖ → z`, `bₖ → x` (both in `ℛ`, `𝔱x < 𝔱z`),
  `d_{W₁}(ν_{z;𝔱x}, δ_x) ≤ liminf d_{W₁}(ν_{aₖ;𝔱bₖ}, δ_{bₖ})`.
* `Thm1560RowNashFloorStatement` (**child**, `Prop_NN_variation_bound`): for `aₖ → z ∈ ℛ` and
  `t₁`, a Nash floor `𝒩_{aₖ}(τ) ≥ -Y'` eventually, for `0 < τ ≤ 𝔱z - t₁ + 1`.
* `Thm1560RowNashFloorPStarStatement` (**child**, the same, uniform on `ℛ ∩ P*(x₀; A, -Tm)`).
* `thm1560RowApproximation_of_children`, `thm1560RowApproximationPStar_of_children`: the two
  frozen statements. The row points `aₖ` are chosen once, from the first child, and the Nash
  floor and the transport bound are read at those same points.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The family point with `z` in the limit and `a k` on row `k`. -/
def limitRowFamilyPoint [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y}
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))} (z : R.flow.SpaceTime)
    (a : ∀ k, (Z (φ k)).slabPair.flow.SpaceTime) :
    ∀ o, (limitRowFamily Z φ R o).flow.SpaceTime
  | none => z
  | some k => a k

/-- Row points `a k` converge to `z` within the correspondence (journal Definition 6.10). -/
def LimitRowPointConverges [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y}
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ)))
    (z : R.flow.SpaceTime) (a : ∀ k, (Z (φ k)).slabPair.flow.SpaceTime) : Prop :=
  C.PointConvergesWithin (fun o => (limitRowFamilyPoint z a o).time)
    (fun o => (limitRowFamilyPoint z a o).point) ∅

/-- Converging row points converge in time. -/
theorem LimitRowPointConverges.tendsto_time [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))}
    {z : R.flow.SpaceTime} {a : ∀ k, (Z (φ k)).slabPair.flow.SpaceTime}
    (h : LimitRowPointConverges C z a) :
    Tendsto (fun k => ((a k).time : ℝ)) atTop (𝓝 (z.time : ℝ)) :=
  h.1

/-! ## The children -/

variable (E) in
/-- **Child (Bamler II, Theorem 9.31 on `ℛ`, kernel convergence of Theorem 9.12(f)).** For a
limit-row slab limit and `z ∈ ℛ` there are row points `aₖ → z` within the correspondence, and for
every `x ∈ ℛ` with `𝔱x < 𝔱z` row points `bₖ → x` with `𝔱bₖ ≤ 𝔱aₖ` and
`Kₖ(aₖ; bₖ) → K(z; x)`.

*Why true.* Smooth convergence on `ℛ` (`ℛ* = ℛ`, `Cor_RRstar_RR`) gives time-preserving maps
`ψₖ` from exhausting open subsets of `ℛ` into the rows with `ψₖ(y) → y` within the
correspondence (Theorem 9.31(c)) and `Kₖ ∘ (ψₖ × ψₖ) → K` locally uniformly on pairs
`t(y) < t(x)` (Theorem 9.31, two-point kernel form). Take `aₖ = ψₖ(z)`, `bₖ = ψₖ(x)` for
`k` large; then `𝔱bₖ = 𝔱x < 𝔱z = 𝔱aₖ`. Point convergence within the correspondence is a tail
property, so the finitely many earlier terms may be taken as `bₖ = aₖ`. -/
def Thm1560RegularKernelApproxStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ z : R.flow.regularPart, ∃ a : ∀ k, (Z (φ k)).slabPair.flow.SpaceTime,
        LimitRowPointConverges C (z : R.flow.SpaceTime) a ∧
        ∀ x : R.flow.regularPart,
          ((x : R.flow.SpaceTime).time : ℝ) < ((z : R.flow.SpaceTime).time : ℝ) →
          ∃ (b : ∀ k, (Z (φ k)).slabPair.flow.SpaceTime) (_ : ∀ k, (b k).time ≤ (a k).time),
            LimitRowPointConverges C (x : R.flow.SpaceTime) b ∧
            Tendsto (fun k => (Z (φ k)).slabPair.flow.regularPartHeatKernel (a k) (b k)) atTop
              (𝓝 (R.flow.regularPartHeatKernel z x))

variable (E) in
/-- **Child (`Thm_ConvImpliesStrict`, lower semicontinuity of `d_{W₁}`).** For row points
`aₖ → z` and `bₖ → x` within the correspondence, `z, x ∈ ℛ`, `𝔱x < 𝔱z` and `𝔱bₖ ≤ 𝔱aₖ`:
`d_{W₁}(ν_{z;𝔱x}, δ_x) ≤ liminf d_{W₁}(ν_{aₖ;𝔱bₖ}, δ_{bₖ})`.

*Why true.* For `s < 𝔱x` and `k` large, `s ≤ 𝔱bₖ` and the kernels are `1`-Lipschitz for
`d_{W₁}` (`d_{W₁}(ν_{x;s}, ν_{y;s})` is nondecreasing in `s`), so
`d_{W₁}(ν_{aₖ;s}, ν_{bₖ;s}) ≤ d_{W₁}(ν_{aₖ;𝔱bₖ}, δ_{bₖ})`. Off the exceptional null sets of
Definition 6.7 (along a subsequence realizing the `liminf`, with summable volumes, a common good
time `s` close to `𝔱x` exists), the embedded `ν_{aₖ;s}`, `ν_{bₖ;s}` converge in ambient `W₁` to
the embedded `ν_{z;s}`, `ν_{x;s}`; the embeddings are isometric, so the triangle inequality gives
`d_{W₁}(ν_{z;s}, ν_{x;s}) ≤ liminf`. Finally `s ↑ 𝔱x`: `x` is regular and the limit is future
continuous, so `d_{W₁}(ν_{z;s}, ν_{x;s}) → d_{W₁}(ν_{z;𝔱x}, δ_x)` (`Thm_ConvImpliesStrict`). -/
def Thm1560KernelTransportLiminfStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (z x : R.flow.regularPart)
        (hxz : (x : R.flow.SpaceTime).time ≤ (z : R.flow.SpaceTime).time),
        ((x : R.flow.SpaceTime).time : ℝ) < ((z : R.flow.SpaceTime).time : ℝ) →
      ∀ (a b : ∀ k, (Z (φ k)).slabPair.flow.SpaceTime) (hab : ∀ k, (b k).time ≤ (a k).time),
        LimitRowPointConverges C (z : R.flow.SpaceTime) a →
        LimitRowPointConverges C (x : R.flow.SpaceTime) b →
        wassersteinOnePrimal
            (R.flow.kernelProbability _ _ hxz (z : R.flow.SpaceTime).point)
            (Measure.dirac (x : R.flow.SpaceTime).point).toProbabilityMeasure ≤
          liminf (fun k => wassersteinOnePrimal
            ((Z (φ k)).slabPair.flow.kernelProbability _ _ (hab k) (a k).point)
            (Measure.dirac (b k).point).toProbabilityMeasure) atTop

variable (E) in
/-- **Child (`Prop_NN_variation_bound`): the Nash floor at row points converging to `z`.** For
`aₖ → z ∈ ℛ` within the correspondence and any `t₁` there is `Y'` with, eventually,
`𝒩_{aₖ}(τ) ≥ -Y'` for `0 < τ ≤ 𝔱z - t₁ + 1`.

*Why true.* `𝒩_{aₖ}` (the smooth pointed Nash entropy of the row, `slab_limitPointedNash_eq`) is
nonincreasing in `τ`, so the floor at the largest admissible `τ` suffices. The pole bound
`𝒩_{pₖ}(1) ≥ -Y` (`LimitRow.entropy`) and `Prop_NN_variation_bound` give the floor once
`d_{W₁}(μₖ_s, ν_{aₖ;s})` is bounded at a fixed time `s < 𝔱z` with room below; this holds
eventually by the convergence within the correspondence and the finite limit distance
(cf. `NoncollapsedRFLimit.eventually_interior_nashFloor`). For `τ` with `𝔱aₖ - τ` before the
slab (`shiftStart → -∞`, so eventually none) the junk value `0` is above `-Y'` once `Y' ≥ 0`. -/
def Thm1560RowNashFloorStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (z : R.flow.regularPart) (a : ∀ k, (Z (φ k)).slabPair.flow.SpaceTime),
        LimitRowPointConverges C (z : R.flow.SpaceTime) a → ∀ t₁ : ℝ, ∃ Y' : ℝ,
        ∀ᶠ k in atTop, ∀ τ ∈ Ioc (0 : ℝ) (((z : R.flow.SpaceTime).time : ℝ) - t₁ + 1),
          -Y' ≤ limitPointedNash (Z (φ k)).slabPair.flow (Module.finrank ℝ E) (a k) τ

variable (E) in
/-- **Child (`Prop_NN_variation_bound`, uniform on `P*`).** For `x₀` at time `0` and
`A, Tm ≥ 0` there is one `Y'` such that for every `z ∈ ℛ ∩ P*(x₀; A, -Tm)` and row points
`aₖ → z` within the correspondence, eventually `𝒩_{aₖ}(τ) ≥ -Y'` for `0 < τ ≤ Tm + 1`.

*Why true.* `x₀` is the point of the singleton slice at `0`, so `ν_{x₀}` is the limit conjugate
heat flow, and `z ∈ P*` gives `d_{W₁}(ν_{x₀;-Tm}, ν_{z;-Tm}) < A`, hence (monotonicity in the
time) `≤ A` at the time `-Tm - 1/2`. By the convergence within the correspondence, eventually
`d_{W₁}(μₖ_s, ν_{aₖ;s}) < A + 1` at a good time `s` near `-Tm - 1/2`, and `𝔱aₖ ≥ -Tm - 1/4`.
`Prop_NN_variation_bound` from the pole bound `𝒩_{pₖ}(1) ≥ -Y` then gives
`𝒩_{aₖ}(Tm + 1) ≥ -Y'` with `Y' = Y'(n, Y, A, Tm)`, and `𝒩_{aₖ}` is nonincreasing in `τ`
(`Lem_limit_HK_bound`, l.4641: `C = C(Y₀, τ₀, A, Tm, ε)`). -/
def Thm1560RowNashFloorPStarStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (x₀ : R.flow.SpaceTime), (x₀.time : ℝ) = 0 → ∀ (A Tm : ℝ≥0)
        (hbase : (x₀.time : ℝ) - (Tm : ℝ) ∈ R.times), ∃ Y' : ℝ,
        ∀ z : R.flow.regularPart,
          (z : R.flow.SpaceTime) ∈ R.flow.parabolicNeighborhood x₀ A Tm 0 hbase →
        ∀ a : ∀ k, (Z (φ k)).slabPair.flow.SpaceTime,
          LimitRowPointConverges C (z : R.flow.SpaceTime) a →
          ∀ᶠ k in atTop, ∀ τ ∈ Ioc (0 : ℝ) ((Tm : ℝ) + 1),
            -Y' ≤ limitPointedNash (Z (φ k)).slabPair.flow (Module.finrank ℝ E) (a k) τ

/-! ## The assembly -/

/-- **`Thm1560RowApproximationStatement` over the kernel, transport and Nash-floor children.**
The row points `aₖ` are those of the kernel child; the floor and the transport bound are read
at them. -/
theorem thm1560RowApproximation_of_children
    (hK : Thm1560RegularKernelApproxStatement.{u} E)
    (hW : Thm1560KernelTransportLiminfStatement.{u} E)
    (hN : Thm1560RowNashFloorStatement.{u} E) :
    Thm1560RowApproximationStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ z t₁
  obtain ⟨a, ha, hx⟩ := hK Y Z hlim φ R C hZ z
  obtain ⟨Y', hY'⟩ := hN Y Z hlim φ R C hZ z a ha t₁
  refine ⟨Y', a, ha.tendsto_time, hY', fun x hxz _ hxlt => ?_⟩
  obtain ⟨b, hab, hb, hKb⟩ := hx x hxlt
  exact ⟨b, hab, hb.tendsto_time, hKb, hW Y Z hlim φ R C hZ z x hxz hxlt a b hab ha hb⟩

/-- **`Thm1560RowApproximationPStarStatement` over the kernel, transport and uniform
Nash-floor children.** The uniform `Y'` is fixed first; for each `z` the row points `aₖ` are
those of the kernel child. -/
theorem thm1560RowApproximationPStar_of_children
    (hK : Thm1560RegularKernelApproxStatement.{u} E)
    (hW : Thm1560KernelTransportLiminfStatement.{u} E)
    (hN : Thm1560RowNashFloorPStarStatement.{u} E) :
    Thm1560RowApproximationPStarStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ x₀ hx₀ A Tm hbase
  obtain ⟨Y', hY'⟩ := hN Y Z hlim φ R C hZ x₀ hx₀ A Tm hbase
  refine ⟨Y', fun z hzP => ?_⟩
  obtain ⟨a, ha, hx⟩ := hK Y Z hlim φ R C hZ z
  refine ⟨a, ha.tendsto_time, hY' z hzP a ha, fun x hxz _ hxlt => ?_⟩
  obtain ⟨b, hab, hb, hKb⟩ := hx x hxlt
  exact ⟨b, hab, hb.tendsto_time, hKb, hW Y Z hlim φ R C hZ z x hxz hxlt a b hab ha hb⟩

end RicciFlow.Bamler.Structure
