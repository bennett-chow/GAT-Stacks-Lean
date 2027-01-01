/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SolitonEmptyExample
import RicciFlow.Bamler.Structure.Thm1569SelfSimilar

/-! # Theorem 15.69, `Δ ≥ 4`: the metric-soliton structure over four children (J707)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69
(`Thm_limit_from_selfsimilar`, TeX l.5581), structure clause l.5593–5598, proof l.5730–5732
("Since the flow of `τ∂_𝔱 - τ∇f_∞` is a dilation on `ℛ`, by Theorem 15.28(c),(d) it extends to a
dilation on `𝒳`. Therefore `(𝒳, ν_{x∞;t})` is a metric soliton and the remaining assertions
follow.").

The frozen node `Thm1569StructureStatement` (`Thm1569SelfSimilar.lean`) is closed in
`thm1569Structure_of_children` over four children, all with the binders of the frozen node.

## Check of the frozen statement (no defect found)

Gaussian test (`ℝⁿ`, `x₀ = (0,0)`, `f = |x|²/4τ`): flow lines of `∂_𝔱 - ∇f` are
`x(t) = |t|^{1/2} y`; `φ_t(x) = |t|^{-1/2} x` is an isometry `(ℝⁿ, d) → (ℝⁿ, |t|^{1/2} d)`;
with `ι = id`, `β = φ_t`, `-t · g∞(dβ v, dβ w) = -t · (v·w)/|t| = v·w = g_t(v, w)`. The clause
`d_{g∞} = d ∘ ι` forces `M∞` connected, which holds since `d_{g_t} = d_t < ∞` on `ℛ_t`
(Thm 15.28(c), l.4997). `IsSolitonTimes` holds since `R.times = Iic 0` (`IsLimitRowSlabLimit`).
`U` dense: the source's "`X∞` = completion of `(M∞, d_{g∞})`" (l.5598).

## Children

* `Thm1569DilationIsometryStatement` (dilation flow on `ℛ` extended to `𝒳`): a complete `X`
  (`= 𝒳_{-1}`), slice isometries `ψ_t : 𝒳_t ≃ᵢ (X, |t|^{1/2} d)` and `U ⊆ X` with
  `ψ_t(ℛ_t) = U` and `t ↦ ψ_t⁻¹ y` a flow line of `∂_𝔱 - ∇f` for `y ∈ U`.
* `Thm1569DilationModelStatement` (measures, Thm 15.28(d) and (15.71)): any such `ψ` is the
  slice map of a `SolitonModel` of `(𝒳_{<0}, ν_{x₀;·})`.
* `Thm1569RegularSliceDenseStatement`: `ℛ_t` is dense in `𝒳_t` for `t < 0`.
* `Thm1569ModelManifoldStatement` (`M∞ = ℛ_{-1}`, `g∞ = g_{-1}`, Thm 15.28(c) and (15.70)): any
  soliton model with these clauses carries the manifold clause.

The glue proves `IsSolitonTimes` and the density of `U` itself.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The regular-part and flow-line clauses of `Thm1569SolitonStructure`, for slice isometries
`ψ_t : 𝒳_t ≃ᵢ (X, |t|^{1/2} d)` (`t < 0`) and `U ⊆ X`: `ψ_t(ℛ_t) = U` for every `t`, and
`t ↦ ψ_t⁻¹(y)` is a flow line of `∂_𝔱 - ∇f` for `y ∈ U`. -/
def Thm1569DilationClauses (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (n : ℕ)
    (x₀ : R.flow.SpaceTime) {X : Type u} [MetricSpace X]
    (ψ : ∀ t : (thm1569Neg R).times,
      (thm1569Neg R).flow.Slice t ≃ᵢ ScaledMetric (solitonScale t) X) (U : Set X) : Prop :=
  (∀ (t : (thm1569Neg R).times) (y : X),
      (⟨⟨t, t.2.2⟩, (ψ t).symm (ScaledMetric.mk y)⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart ↔
        y ∈ U) ∧
    ∀ y ∈ U, ∃ γ : ℝ → R.flow.SpaceTime,
      (∀ t : (thm1569Neg R).times, γ t = ⟨⟨t, t.2.2⟩, (ψ t).symm (ScaledMetric.mk y)⟩) ∧
      Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ (thm1569Neg R).times

/-! ## The children -/

variable (E) in
/-- **Child 1: the dilation flow extends to slice isometries** (TeX l.5730–5731). In the
setting of `Thm1569StructureStatement`, there are a complete metric space `X`, isometries
`ψ_t : 𝒳_t ≃ᵢ (X, |t|^{1/2} d)` for `t < 0` and `U ⊆ X` with the clauses
`Thm1569DilationClauses`.

*Why true.* `X = 𝒳_{-1}`, `U = ℛ_{-1}`. By `Thm1569Complete` every `y ∈ ℛ_{-1}` lies on a flow
line `γ_y` of `∂_𝔱 - ∇f` defined for all `σ < 0`, unique by ODE uniqueness in regular charts;
`Ψ_t y := γ_y(t)` is a bijection `ℛ_{-1} → ℛ_t` (reverse flow lines). By (15.70) the Lie
derivative of `g` along `∂_𝔱 - ∇f` is `-2Ric - 2∇²f = -g/τ`, so `Ψ_t^* g_t = |t| g_{-1}`; by
Thm 15.28(c) (`Δ ≥ 4`, `d_{g_t} = d_t` on `ℛ_t`) `Ψ_t` scales `d` by `|t|^{1/2}`. `ℛ_s` is
dense in the complete `𝒳_s` (child 3), so `Ψ_t` extends to a surjective isometry
`(𝒳_{-1}, |t|^{1/2} d_{-1}) → (𝒳_t, d_t)` mapping `ℛ_{-1}` onto `ℛ_t`, hence `𝒮_{-1}` onto `𝒮_t`;
`ψ_t` is its inverse. Est. 250–400 lines (split: flow map on `ℛ`; metric scaling; the generic
dense-isometry extension). -/
def Thm1569DilationIsometryStatement (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 4 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow n x₀ → Thm1569ScalarEq R.flow n x₀ W →
        Thm1569KernelIdentity R.flow n x₀ → Thm1569Complete R.flow n x₀ →
        ∃ (X : Type u) (_ : MetricSpace X) (_ : MeasurableSpace X) (_ : BorelSpace X),
          CompleteSpace X ∧
          ∃ (ψ : ∀ t : (thm1569Neg R).times,
              (thm1569Neg R).flow.Slice t ≃ᵢ ScaledMetric (solitonScale t) X) (U : Set X),
            Thm1569DilationClauses R n x₀ ψ U

variable (E) in
/-- **Child 2: the slice isometries carry a soliton model** (journal Def. 3.42; TeX l.5731,
"by Theorem 15.28(c),(d) it extends to a dilation on `𝒳`"). In the setting of
`Thm1569StructureStatement`, any slice isometries `ψ` with the clauses `Thm1569DilationClauses`
are the slice maps of a `SolitonModel` of `((𝒳_{<0}), ν_{x₀;·})`.

*Why true.* By the clauses, `ψ_{t'}⁻¹ ∘ ψ_t` is the time-`t'` map of the flow lines of
`∂_𝔱 - ∇f` on `ℛ_t` (ODE uniqueness), and is determined on `𝒳_t` by continuity (`ℛ_t` dense,
child 3). `R.conjugate = ν_{x₀;·}` (`𝒳_0 = {x₀}` by full support). Invariance of `ν_{x₀}`:
`K(x₀;·)` scales by `λ^{-n/2}` along the flow (`thm1569DilationPotential'`, (15.71)) and
`dg` by `λ^{n/2}` (trace of (15.70)), and `ν_{x₀;t}(𝒮_t) = 0` (Thm 15.28(b)); so `potential`
`= (ψ_{-1})_* ν_{x₀;-1}` satisfies `map_probability`. Kernels: for regular `x`, (15.71) and
Thm 15.28(d) (bounded heat flows on `ℛ` are heat flows of `𝒳`) give
`(ψ_s)_* ν_{x;s} = (ψ_{λs})_* ν_{ψ_{λt}⁻¹ψ_t x; λs}`; for singular `x` by `W₁`-continuity of
`x ↦ ν_{x;s}`. So `measure σ y := (ψ_{-e^σ})_* ν_{ψ_{-1}⁻¹ y; -e^σ}` satisfies `map_kernel`.
Est. 300–450 lines (split: potential invariance; regular-point kernel equivariance via 15.28(d);
continuity extension; structure assembly). -/
def Thm1569DilationModelStatement (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 4 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow n x₀ → Thm1569ScalarEq R.flow n x₀ W →
        Thm1569KernelIdentity R.flow n x₀ → Thm1569Complete R.flow n x₀ →
        ∀ (hI : IsSolitonTimes (thm1569Neg R).times) (X : Type u) [MetricSpace X]
          [MeasurableSpace X] [BorelSpace X], CompleteSpace X →
        ∀ (ψ : ∀ t : (thm1569Neg R).times,
            (thm1569Neg R).flow.Slice t ≃ᵢ ScaledMetric (solitonScale t) X) (U : Set X),
          Thm1569DilationClauses R n x₀ ψ U →
          ∃ S : SolitonModel hI (thm1569Neg R).flow (thm1569Neg R).conjugate X, S.slice = ψ

variable (E) in
/-- **Child 3: the regular slices are dense** (used at TeX l.5731 to extend the dilation from
`ℛ` to `𝒳`; l.5598 "`X∞` the completion of `(M∞, d_{g∞})`"). For every `t < 0`, `ℛ_t` is dense
in `𝒳_t`.

*Why true.* By Thm 15.28(b) (`Δ ≥ 3`, l.4996) the singular set `𝒮*_t ⊇ 𝒮_t` is a null set for
every `t ≠ 0`, in particular `ν_{x₀;t}(𝒳_t ∖ ℛ_t) = 0`; `R.conjugate` has full support
(`MetricFlowPair.fullSupport`), so every nonempty open subset of `𝒳_t` has positive
`ν_{x₀;t}`-measure and meets `ℛ_t`. Est. 60–120 lines over the 15.28(b) node. -/
def Thm1569RegularSliceDenseStatement (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 4 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ t : (thm1569Neg R).times,
        Dense {y : (thm1569Neg R).flow.Slice t |
          (⟨⟨t, t.2.2⟩, y⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart}

variable (E) in
/-- **Child 4: the manifold clause** (TeX l.5594–5598: `ℛ = M∞ × (-T∞, 0)`, `g_t = |t| g∞`). In
the setting of `Thm1569StructureStatement`, any soliton model `S` on a complete `X` with a dense
`U` satisfying the regular-part and flow-line clauses carries a Riemannian `n`-manifold
`(M∞, g∞)` and `ι : M∞ → X` onto `U`, distance-preserving for `d_{g∞}`, with `g_t = |t| g∞`
through `ι` in every regular chart.

*Why true.* `M∞ = ℛ_{-1}` with the smooth structure of the regular charts and `g∞ = g_{-1}`,
`ι = φ_{-1}|ℛ_{-1}`: `range ι = U` by the regular-part clause; `edist (ι a) (ι b) = d_{-1}(a, b)`
(`solitonScale (-1) = 1`) `= d_{g_{-1}}(a, b)` by Thm 15.28(c) (`Δ ≥ 4`). If
`ι ∘ β = φ_t ∘ c.slice`, then (`ι` injective) `β` maps `q` to the time-`-1` point of the flow
line through `c.slice q`, i.e. `β` is the flow map of `∂_𝔱 - ∇f` from `t` to `-1` read in the
chart, smooth by smooth dependence on initial data; `β^* g_{-1} = |t|⁻¹ g_t` by (15.70)
(`L_{∂_𝔱 - ∇f} g = -g/τ`). Est. 250–400 lines (split: manifold structure on `ℛ_{-1}`; distance;
chart reading of the flow map; metric scaling). -/
def Thm1569ModelManifoldStatement (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 4 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow n x₀ → Thm1569ScalarEq R.flow n x₀ W →
        Thm1569KernelIdentity R.flow n x₀ → Thm1569Complete R.flow n x₀ →
        ∀ (hI : IsSolitonTimes (thm1569Neg R).times) (X : Type u) [MetricSpace X]
          [MeasurableSpace X] [BorelSpace X]
          (S : SolitonModel hI (thm1569Neg R).flow (thm1569Neg R).conjugate X) (U : Set X),
          CompleteSpace X → Dense U →
          (∀ (t : (thm1569Neg R).times) (y : X),
            (⟨⟨t, t.2.2⟩, S.phiInv t y⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart ↔ y ∈ U) →
          (∀ y ∈ U, ∃ γ : ℝ → R.flow.SpaceTime,
            (∀ t : (thm1569Neg R).times, γ t = ⟨⟨t, t.2.2⟩, S.phiInv t y⟩) ∧
            Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ (thm1569Neg R).times) →
          ∃ (Minf : Type u) (_ : TopologicalSpace Minf)
            (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) Minf) (_ : IsManifold (𝓡 n) ∞ Minf)
            (ginf : SmoothRiemannianMetric (𝓡 n) Minf) (ι : Minf → X),
            range ι = U ∧
            (∀ a b, riemannianEDistOf (I := 𝓡 n) ginf a b = edist (ι a) (ι b)) ∧
            ∀ (t : (thm1569Neg R).times) (c : R.flow.RegularChart) (ht : (t : ℝ) ∈ c.openTimes)
              (β : c.Carrier → Minf), (∀ q, ι (β q) = S.phi t (c.slice ⟨t, ht.1⟩ q)) →
              ContMDiff (𝓡 c.dim) (𝓡 n) ∞ β ∧
                ∀ (q : c.Carrier) (v w : TangentSpace (𝓡 c.dim) q),
                  (c.metric t).inner q v w =
                    -(t : ℝ) * ginf.inner (β q) (mfderiv (𝓡 c.dim) (𝓡 n) β q v)
                      (mfderiv (𝓡 c.dim) (𝓡 n) β q w)

/-! ## The glue -/

/-- Under `R.times = Iic 0`, the negative times `(-∞, 0)` are soliton times. -/
theorem thm1569Neg_isSolitonTimes {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (hR : R.times = Iic 0) : IsSolitonTimes (thm1569Neg R).times := by
  change IsSolitonTimes (Iio 0 ∩ R.times)
  rw [hR, inter_eq_left.mpr Iio_subset_Iic_self]
  exact isSolitonTimes_Iio

/-- The preimage of a dense set of `𝒳_t` under `φ_t⁻¹` is dense in the model (`t < 0`). -/
theorem solitonModel_dense_of_slice {I : Set ℝ} {hI : IsSolitonTimes I} {F : MetricFlow.{u} I}
    {μ : F.ConjugateHeatFlow} {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (S : SolitonModel hI F μ X) (t : I) {D : Set (F.Slice t)} (hD : Dense D) {U : Set X}
    (hU : ∀ y, S.phiInv t y ∈ D ↔ y ∈ U) : Dense U := by
  have : NeZero (solitonScale (t : ℝ)) := ⟨(solitonScale_pos (hI.neg t.2)).ne'⟩
  have hcont : Continuous (S.phi t) :=
    ScaledMetric.continuous_val.comp (S.slice t).continuous
  have hsurj : Function.Surjective (S.phi t) := fun y =>
    ⟨S.phiInv t y, by simp [SolitonModel.phi, SolitonModel.phiInv]⟩
  refine (hsurj.denseRange.dense_image hcont hD).mono ?_
  rintro _ ⟨x, hx, rfl⟩
  refine (hU _).mp ?_
  simpa [SolitonModel.phi, SolitonModel.phiInv] using hx

/-- **`Thm1569StructureStatement` over its four children.** `IsSolitonTimes` from
`R.times = Iic 0`; child 1 gives `X`, `ψ`, `U`; child 2 the soliton model `S` with slice maps
`ψ`; the clauses transfer to `S.phiInv`; `U` is dense since `ℛ_t` is (child 3) and `φ_t` is a
surjective homeomorphism; child 4 gives the manifold clause. -/
theorem thm1569Structure_of_children {n Δ : ℕ}
    (hIso : Thm1569DilationIsometryStatement.{u} E n Δ)
    (hMod : Thm1569DilationModelStatement.{u} E n Δ)
    (hDense : Thm1569RegularSliceDenseStatement.{u} E n Δ)
    (hMan : Thm1569ModelManifoldStatement.{u} E n Δ) :
    Thm1569StructureStatement.{u} E n Δ := by
  intro _ hn hcsr hΔ Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hcomp
  have hI := thm1569Neg_isSolitonTimes (R := R) hZ.2.1
  obtain ⟨X, i1, i2, i3, hX, ψ, U, hreg, hflow⟩ :=
    hIso hn hcsr hΔ Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hcomp
  obtain ⟨S, hS⟩ :=
    hMod hn hcsr hΔ Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hcomp hI X hX ψ U
      ⟨hreg, hflow⟩
  have hinv : ∀ t y, S.phiInv t y = (ψ t).symm (ScaledMetric.mk y) := by
    intro t y
    simp [SolitonModel.phiInv, hS]
  have hreg' : ∀ (t : (thm1569Neg R).times) (y : X),
      (⟨⟨t, t.2.2⟩, S.phiInv t y⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart ↔ y ∈ U := by
    intro t y
    rw [hinv]
    exact hreg t y
  have hflow' : ∀ y ∈ U, ∃ γ : ℝ → R.flow.SpaceTime,
      (∀ t : (thm1569Neg R).times, γ t = ⟨⟨t, t.2.2⟩, S.phiInv t y⟩) ∧
      Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ (thm1569Neg R).times := by
    intro y hy
    obtain ⟨γ, hγ, hfl⟩ := hflow y hy
    exact ⟨γ, fun t => by rw [hinv]; exact hγ t, hfl⟩
  obtain ⟨t₀⟩ : Nonempty (thm1569Neg R).times := hI.nonempty.to_subtype
  have hdense : Dense U :=
    solitonModel_dense_of_slice S t₀ (hDense hn hcsr hΔ Y Z hlim φ R C hZ hW t₀)
      (fun y => hreg' t₀ y)
  exact ⟨hI, X, i1, i2, i3, S, hX, U, hdense, hreg', hflow',
    hMan hn hcsr hΔ Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hcomp hI X S U hX hdense
      hreg' hflow'⟩

end RicciFlow.Bamler.Structure
