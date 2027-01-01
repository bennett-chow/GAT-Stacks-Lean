/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueAssembly

/-! # Centre-of-mass gluing: construction and transfer

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31; journal
Theorem 9.21), gluing of the chartwise maps; Hamilton 1995, *A compactness property for
solutions of the Ricci flow*, §4 (centre of mass of nearby maps).

`limitRowGlueLocalGlued_of_children` proves `LimitRowGlueLocalGluedStatement E` from one
construction child and five transfer children.

* `LimitRowGlueCenterStatement E` (**construction**): over a local atlas `A` there are maps
  `ψ_k` (`LimitRowGlueCenterData A`) which are `C⁰`-close to each `ψ^α_k` on compacta of `W_α`,
  eventually injective and smooth on compacta of each `W_α`, and which factor through every
  local map by a time-preserving reparametrization: `ψ_k = ψ^α_k ∘ Θ^α_k` on compacta of `W_α`
  for large `k`, with `Θ^α_k → id` locally uniformly and, read through every regular chart
  (`lrgcRead`), in `C^∞` on compacta, jointly and on every slice.
* `LimitRowGlueCenterSliceMetricStatement`, `…JointMetricStatement`, `…TimeVectorStatement`,
  `…DensityStatement`, `…KernelStatement` (**transfer**): for every such datum the glued maps
  have, on each `W_α`, the corresponding convergence field of `LimitRowGlueLocalGlued`.

The assembly is proved here; it uses one datum `D` for all six fields.

*Why the construction is true.* Choose a locally finite smooth partition of unity `λ_β` on
`ℛ*` subordinate to `W_β` (the regular charts of `R` are smoothly compatible on `ℛ*`: condition
(4) of `RegularChart` forces their transitions to be smooth, time-preserving slice isometries).
For a compact `K ⊆ ℛ*` and large `k`, the points `ψ^β_k(x)`, `λ_β(x) > 0`, lie in a
`g_k(T_k + t(x))`-ball much smaller than the convexity radius there (`close`, and the bounded
geometry of the images coming from `slice_metric`); `ψ_k(x)` is their weighted
`g_k(T_k + t(x))`-centre of mass. Pulled back by `ψ^α_k` (a local diffeomorphism for large `k`,
since the charts through `ℛ*` have dimension `dim E`, `limitRowStarDim`), the points become
`τ^{αβ}_k(x) = (ψ^α_k)⁻¹ψ^β_k(x)`, and `τ^{αβ}_k → id` in `C^∞` (isometries between metrics
that converge in `C^∞`, and `C⁰`-close to the identity; in time through `time_vector`). The
centre of mass depends smoothly on the metric, the points and the weights (implicit function
theorem), so `Θ^α_k = (ψ^α_k)⁻¹ ∘ ψ_k`, the centre of mass of the `τ^{αβ}_k(x)` for the pulled
back metric, tends to the centre of mass of the constant points `x` for `g^∞`, namely `x`.
Injectivity: near the diagonal by the `C¹`-closeness to `ψ^α_k`, away from it by `separated`.

*Why the transfers are true.* In a chart, `Ψ_k = Ψ^α_k ∘ (σ, θ_k)` near every compact set for
large `k`, with `θ_k = lrgcRead Θ^α_k → snd` in `C^∞`. The coordinate expressions of the fields
are smooth functions of the jets of `Ψ^α_k` (the rows are smooth Ricci flows on the window
times, and their kernels are smooth before the pole time), and the chain rule writes each field
of `Ψ_k` as the field of `Ψ^α_k` composed with a map built from `(σ, θ_k, D θ_k)`, which tends to
the corresponding map built from the identity. `MapCInfConvergenceOnCompacts.comp` and its local
forms give the `C^∞` fields; the kernel field is uniform convergence of
`K_k ∘ (ψ^α_k × ψ^β_k)` composed with `Θ^α_k × Θ^β_k → id`, and continuity of the limit kernel.

*A fixed background metric does not work.* Taking centres of mass in `g_k(T_k)` instead of
`g_k(T_k + t(x))` would fail: the image of `W_α` at a time `σ < 0` need not have controlled
geometry at time `T_k` (a singularity may form in `(T_k + σ, T_k]`), and the field `near` is
measured in `g_k(T_k + t(x))`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

/-! ## Reading a space-time self-map through a regular chart -/

section ChartRead

variable {I : Set ℝ} {F : MetricFlow.{u} I}

open scoped Classical in
/-- The carrier point of a space-time point `x` through a regular chart `c`, and `y₀` if `x` is
not in the image of `c`. -/
def lrgcChartInv (c : F.RegularChart) (y₀ : c.Carrier) (x : F.SpaceTime) : c.Carrier :=
  if h : ∃ p : c.Carrier × c.times, c.toSpaceTime p = x then (Classical.choose h).1 else y₀

/-- `lrgcChartInv` inverts the chart on its image. -/
theorem lrgcChartInv_toSpaceTime (c : F.RegularChart) (y₀ : c.Carrier)
    (p : c.Carrier × c.times) : lrgcChartInv c y₀ (c.toSpaceTime p) = p.1 := by
  have h : ∃ p' : c.Carrier × c.times, c.toSpaceTime p' = c.toSpaceTime p := ⟨p, rfl⟩
  rw [lrgcChartInv, dite_eq_left_of_eq_true (eq_true h)]
  exact congrArg Prod.fst (c.injective_toSpaceTime (Classical.choose_spec h))

open scoped Classical in
/-- The spatial chart read `(σ, z) ↦ c'(c⁻¹(Θ(c(c'⁻¹ z, σ))))` of a space-time self-map `Θ`
through a regular chart `c` and a chart `c'` of its carrier; it is `z` off the chart times, and
`c'(c'⁻¹ z)` where `Θ` leaves the image of `c`. -/
def lrgcRead (Θ : F.SpaceTime → F.SpaceTime) (c : F.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))) :
    ℝ × EuclideanSpace ℝ (Fin c.dim) → EuclideanSpace ℝ (Fin c.dim) :=
  fun q => if h : q.1 ∈ c.times then
    c' (lrgcChartInv c (c'.symm q.2) (Θ (c.toSpaceTime (c'.symm q.2, ⟨q.1, h⟩))))
  else q.2

/-- The chart read of the identity is the second coordinate on the chart target (a check of
the definition). -/
theorem lrgcRead_id (c : F.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    {q : ℝ × EuclideanSpace ℝ (Fin c.dim)} (hq : q.2 ∈ c'.target) :
    lrgcRead (fun x => x) c c' q = q.2 := by
  unfold lrgcRead
  split_ifs with h
  · rw [lrgcChartInv_toSpaceTime]
    exact c'.right_inv hq
  · rfl

end ChartRead

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open scoped Classical in
/-- **Centre-of-mass data over a local atlas**: maps `ψ_k : X^∞ → M_{φ(κ k)}`, `C⁰`-close to
each local map `ψ^α_k` on compacta of `W_α`, eventually injective and smooth there, and
time-preserving reparametrizations `Θ^α_k` with `ψ_k = ψ^α_k ∘ Θ^α_k` on compacta of `W_α` for
large `k` and `Θ^α_k → id` (locally uniformly, and in `C^∞` through every regular chart, jointly
at interior chart times and on every slice). A statement shape, not a hypothesis. -/
structure LimitRowGlueCenterData [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {M : ℕ} {a : ℝ}
    {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)} {hR : R.times = Iic 0}
    {κ : ℕ → ℕ} (A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hR κ) where
  /-- The spatial parts of the glued maps `x ↦ (ψ_k x, T_k + t(x))`. -/
  map : ∀ k : ℕ, R.flow.SpaceTime → (Z (φ (κ k))).M
  /-- On compacta of `W_α`, `ψ_k` is `g_k`-close to `ψ^α_k` for large `k`. -/
  near : ∀ α, ∀ K : Set R.flow.SpaceTime, IsCompact K → K ⊆ A.dom α →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ x ∈ K,
      riemannianEDistOf (I := 𝓘(ℝ, E))
        ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + x.time)) (map k x) (A.map α k x) <
        ENNReal.ofReal ε
  /-- For large `k`, `ψ_k` is injective on a compact `K ⊆ W_α`. -/
  eventually_injOn : ∀ α, ∀ K : Set R.flow.SpaceTime, IsCompact K → K ⊆ A.dom α →
    ∀ᶠ k in atTop, ∀ x ∈ K, ∀ y ∈ K, (x.time : ℝ) = y.time → map k x = map k y → x = y
  /-- For large `k`, the slices of `ψ_k` are smooth on a compact `K ⊆ W_α`. -/
  eventually_slice_smooth : ∀ α, ∀ K : Set R.flow.SpaceTime, IsCompact K → K ⊆ A.dom α →
    ∀ᶠ k in atTop, ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.times),
      ContMDiffOn (𝓡 c.dim) 𝓘(ℝ, E) ∞ (fun y => map k (c.toSpaceTime (y, ⟨s, hs⟩)))
        {y | c.toSpaceTime (y, ⟨s, hs⟩) ∈ K}
  /-- For large `k`, the space-time reads of `ψ_k` are smooth on a compact `K ⊆ W_α`. -/
  eventually_joint_smooth : ∀ α, ∀ K : Set R.flow.SpaceTime, IsCompact K → K ⊆ A.dom α →
    ∀ᶠ k in atTop, ∀ (c : R.flow.RegularChart),
      ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
        ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) 𝓘(ℝ, E) ∞
          (lrstRead (map k) (Z (φ (κ k))).p c c') (lrstChartRegion₀ c c' K)
  /-- The reparametrizations `Θ^α_k` of `X^∞`. -/
  reparam : A.ι → ℕ → R.flow.SpaceTime → R.flow.SpaceTime
  /-- `Θ^α_k` preserves time. -/
  reparam_time : ∀ α k x, ((reparam α k x).time : ℝ) = x.time
  /-- On a compact `K ⊆ W_α`, for large `k`, `Θ^α_k` maps `K` into a fixed compact `K' ⊆ W_α`
  and `ψ_k = ψ^α_k ∘ Θ^α_k`. -/
  reparam_eq : ∀ α, ∀ K : Set R.flow.SpaceTime, IsCompact K → K ⊆ A.dom α →
    ∃ K' : Set R.flow.SpaceTime, IsCompact K' ∧ K' ⊆ A.dom α ∧ ∀ᶠ k in atTop, ∀ x ∈ K,
      reparam α k x ∈ K' ∧ map k x = A.map α k (reparam α k x)
  /-- `Θ^α_k → id` locally uniformly on `W_α`. -/
  reparam_tendsto : ∀ α, ∀ x ∈ A.dom α, ∀ N ∈ 𝓝 x, ∃ N' ∈ 𝓝 x, ∀ᶠ k in atTop, ∀ y ∈ N',
    reparam α k y ∈ N
  /-- For large `k`, the chart reads of `Θ^α_k` are smooth at each point of a compact set of
  chart coordinates over `W_α`. -/
  reparam_joint_smooth : ∀ α, ∀ (c : R.flow.RegularChart),
    ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
    ∀ Q : Set (ℝ × EuclideanSpace ℝ (Fin c.dim)), IsCompact Q →
      Q ⊆ lrstChartRegion₀ c c' (A.dom α) →
      ∀ᶠ k in atTop, ∀ q ∈ Q, ContDiffAt ℝ ∞ (lrgcRead (reparam α k) c c') q
  /-- The chart reads of `Θ^α_k` tend to the spatial coordinate in `C^∞` on compacta of chart
  coordinates over `W_α`. -/
  reparam_joint : ∀ α, ∀ (c : R.flow.RegularChart),
    ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
    MapCInfConvergenceOnCompacts (lrstChartRegion₀ c c' (A.dom α))
      (fun k => lrgcRead (reparam α k) c c') Prod.snd
  /-- For large `k`, the slice reads of `Θ^α_k` are smooth at each point of a compact set of
  slice coordinates over `W_α`, at every chart time. -/
  reparam_slice_smooth : ∀ α, ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.times),
    ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
    ∀ Q : Set (EuclideanSpace ℝ (Fin c.dim)), IsCompact Q → Q ⊆ c'.target →
      (∀ z ∈ Q, c.toSpaceTime (c'.symm z, ⟨s, hs⟩) ∈ A.dom α) →
      ∀ᶠ k in atTop, ∀ z ∈ Q, ContDiffAt ℝ ∞ (fun w => lrgcRead (reparam α k) c c' (s, w)) z
  /-- The slice reads of `Θ^α_k` tend to the identity in `C^∞` on compacta of slice
  coordinates over `W_α`, at every chart time. -/
  reparam_slice : ∀ α, ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.times),
    ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
    MapCInfConvergenceOnCompacts
      {z | z ∈ c'.target ∧ c.toSpaceTime (c'.symm z, ⟨s, hs⟩) ∈ A.dom α}
      (fun k w => lrgcRead (reparam α k) c c' (s, w)) (fun w => w)

variable (E) in
/-- **Child (construction: centre of mass with reparametrizations).** In the situation of the
core, over every local atlas along a subsequence `κ` there is centre-of-mass data. See the
module docstring for why it is true. -/
def LimitRowGlueCenterStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      ∀ hZ : IsLimitRowSlabLimit Z φ R C, ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)),
      ∀ κ : ℕ → ℕ, StrictMono κ →
        ∀ A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hZ.2.1 κ,
        Nonempty (LimitRowGlueCenterData A)

variable (E) in
/-- **Child (transfer of the slice metrics).** For centre-of-mass data over a local atlas,
`ψ_k^* g_k(T_k + s) → g^∞_s` in `C^∞` on compacta of `(W_α)_s`, in every chart. True by the
chain rule through `ψ_k = ψ^α_k ∘ Θ^α_k` and `reparam_slice`: see the module docstring. -/
def LimitRowGlueCenterSliceMetricStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      ∀ hZ : IsLimitRowSlabLimit Z φ R C, ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)),
      ∀ κ : ℕ → ℕ, StrictMono κ →
        ∀ A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hZ.2.1 κ,
        ∀ D : LimitRowGlueCenterData A,
        ∀ α, ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.times),
        ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier, ∀ K ⊆ c'.target, IsCompact K →
        (∀ z ∈ K, c.toSpaceTime (c'.symm z, ⟨s, hs⟩) ∈ A.dom α) →
        ∀ p : ℕ, MapCPConvergenceOn
          (K ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin c.dim)) 1 ×ˢ
            Metric.closedBall (0 : EuclideanSpace ℝ (Fin c.dim)) 1)) p
          (fun k => rowSliceMetricCoord ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + s))
            (fun y => D.map k (c.toSpaceTime (y, ⟨s, hs⟩))) c')
          (sliceMetricCoord (c.metric s) c')

variable (E) in
/-- **Child (transfer of the space-time metrics).** For centre-of-mass data over a local atlas,
`ψ_k^* g_k → g^∞` jointly in `C^∞` on space-time compacta of `W_α`. True by the chain rule
through `ψ_k = ψ^α_k ∘ Θ^α_k` and `reparam_joint`: see the module docstring. -/
def LimitRowGlueCenterJointMetricStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      ∀ hZ : IsLimitRowSlabLimit Z φ R C, ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)),
      ∀ κ : ℕ → ℕ, StrictMono κ →
        ∀ A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hZ.2.1 κ,
        ∀ D : LimitRowGlueCenterData A,
        ∀ α, ∀ c : R.flow.RegularChart, ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
        MapCInfConvergenceOnCompacts (lrstChartRegion c c' (A.dom α))
          (fun k => lrstRowMetricCoord (Z (φ (κ k))).S.base.metric (Z (φ (κ k))).T (D.map k)
            c c')
          (lrstChartMetricCoord c c')

variable (E) in
/-- **Child (transfer of the time vector).** For centre-of-mass data over a local atlas,
`ψ_k^* ∂_t → ∂_t` jointly in `C^∞` on space-time compacta of `W_α`. True by the chain rule
through `ψ_k = ψ^α_k ∘ Θ^α_k`: the time coefficient of `ψ_k` is that of `ψ^α_k` plus the metric
coefficient of `ψ^α_k` against `∂_σ θ_k → 0`; see the module docstring. -/
def LimitRowGlueCenterTimeVectorStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      ∀ hZ : IsLimitRowSlabLimit Z φ R C, ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)),
      ∀ κ : ℕ → ℕ, StrictMono κ →
        ∀ A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hZ.2.1 κ,
        ∀ D : LimitRowGlueCenterData A,
        ∀ α, ∀ c : R.flow.RegularChart, ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
        MapCInfConvergenceOnCompacts (lrstChartRegion c c' (A.dom α))
          (fun k => lrstTimeCoord (Z (φ (κ k))).S.base.metric (Z (φ (κ k))).T (D.map k)
            (Z (φ (κ k))).p c c')
          (fun _ => 0)

open scoped Classical in
variable (E) in
/-- **Child (transfer of the density).** For centre-of-mass data over a local atlas,
`v_k ∘ ψ_k → v^∞` jointly in `C^∞` on space-time compacta of `W_α`. True since
`v_k ∘ Ψ_k = (v_k ∘ Ψ^α_k) ∘ (σ, θ_k)` near compacta for large `k`, with `v_k ∘ Ψ^α_k` smooth
(the pole kernel is smooth before the pole time) and `C^∞`-convergent (`density_joint`). -/
def LimitRowGlueCenterDensityStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      ∀ hZ : IsLimitRowSlabLimit Z φ R C, ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)),
      ∀ κ : ℕ → ℕ, StrictMono κ →
        ∀ A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hZ.2.1 κ,
        ∀ D : LimitRowGlueCenterData A,
        ∀ α, ∀ c : R.flow.RegularChart, ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
        MapCInfConvergenceOnCompacts (lrstChartRegion₀ c c' (A.dom α))
          (fun k q => if h : q.1 ∈ c.times then
              (Z (φ (κ k))).K (Z (φ (κ k))).p (Z (φ (κ k))).T
                (lrstSliceRead (D.map k) c c' q.1 h q.2) ((Z (φ (κ k))).T + q.1)
            else 0)
          (fun q => lrstChartFun c (limitRowStarDensity R hZ.2.1) q.1 (c'.symm q.2))

variable (E) in
/-- **Child (transfer of the kernel).** For centre-of-mass data over a local atlas, two-point
kernel convergence along `ψ_k` on compacta of `{(x, y) ∈ W_α × W_β : t(y) < t(x)}`. True since
`K_k(ψ_k x, ψ_k y) = K_k(ψ^α_k Θ^α_k x, ψ^β_k Θ^β_k y)` for large `k`, the field `kernel_pairs`
of the atlas is uniform on a compact set containing `(Θ^α_k x, Θ^β_k y)`, and the limit kernel
is uniformly continuous there (a uniform limit of continuous functions). -/
def LimitRowGlueCenterKernelStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      ∀ hZ : IsLimitRowSlabLimit Z φ R C, ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)),
      ∀ κ : ℕ → ℕ, StrictMono κ →
        ∀ A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hZ.2.1 κ,
        ∀ D : LimitRowGlueCenterData A,
        ∀ α β, ∀ K : Set (R.flow.SpaceTime × R.flow.SpaceTime), IsCompact K →
        (∀ z ∈ K, z.1 ∈ A.dom α ∧ z.2 ∈ A.dom β ∧ (z.2.time : ℝ) < z.1.time) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ z ∈ K,
          |(Z (φ (κ i))).K (D.map i z.1) ((Z (φ (κ i))).T + z.1.time) (D.map i z.2)
              ((Z (φ (κ i))).T + z.2.time) - R.flow.regularPartHeatKernel z.1 z.2| < ε

/-- **Centre-of-mass gluing over its children** (construction; five transfers). One datum `D`
supplies the map and all fields. -/
theorem limitRowGlueLocalGlued_of_children (hcen : LimitRowGlueCenterStatement.{u} E)
    (hsm : LimitRowGlueCenterSliceMetricStatement.{u} E)
    (hjm : LimitRowGlueCenterJointMetricStatement.{u} E)
    (htv : LimitRowGlueCenterTimeVectorStatement.{u} E)
    (hden : LimitRowGlueCenterDensityStatement.{u} E)
    (hker : LimitRowGlueCenterKernelStatement.{u} E) :
    LimitRowGlueLocalGluedStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ A
  obtain ⟨D⟩ := hcen Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ A
  exact ⟨{ map := D.map
           near := D.near
           eventually_injOn := D.eventually_injOn
           eventually_slice_smooth := D.eventually_slice_smooth
           eventually_joint_smooth := D.eventually_joint_smooth
           slice_metric := hsm Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ A D
           joint_metric := hjm Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ A D
           time_vector := htv Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ A D
           density_joint := hden Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ A D
           kernel_pairs := hker Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ A D }⟩

end RicciFlow.Bamler.Structure
