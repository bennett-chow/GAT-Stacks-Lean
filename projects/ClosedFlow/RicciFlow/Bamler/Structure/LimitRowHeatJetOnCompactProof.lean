/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowCoordJetOnCompactProof
import RicciFlow.Bamler.Structure.LimitRowKernelJetOnCompactProof

/-! # The heat jet on compacta of `ℛ*` over a coordinate-ball child (child J-heat)

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, Theorem 9.31 (`Thm_smooth_convergence`);
Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.7129 ("standard local derivative
estimates").

`limitRowHeatJetOnCompact_of_children` proves `LimitRowHeatJetOnCompactStatement`
(`WeakBckwdsDevRowCoordJetOnCompactProof.lean`) over one child (**open**),
`LimitRowHeatJetChartBallStatement`: the same two bounds at the chart points of a closed
coordinate ball `B̄(w, ε)` whose double `B(w, 2ε)` lies in the chart region of `ℛ*`.

`limitRowHeatJetChartBall_of_grad` proves that child over the open child
`LimitRowHeatChartReadGradStatement` (the chart gradient of the reads
`(σ, z) ↦ u_k(T_k + σ, Ψ_k(σ, z))`, the `'`-maps sibling of the proved `limitRowHeatChartGrad`),
and `limitRowHeatJetOnCompact_of_grad` composes the two.

Proved here: the localization, as `limitRowKernelJetOnCompact_of_children`. Every `θ ∈ Q ⊆ ℛ*`
lies in a regular chart `c` with interior time (`exists_regularChart_interior`); with the atlas
chart `c'` at its chart point, the chart region of `ℛ*` is open (`isOpen_limitRowStar`), so it
contains a ball `B(w, 2ε)` about `w = (t(θ), c' y)`; the chart image of `B(w, ε)` is a
space-time neighbourhood of `θ` (open embedding of `c`), and compactness
(`limitRowKernelJet_of_local`) gives one bound on `Q`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The heat jet at a point -/

section Glued

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow) (Iic (0 : ℝ))}
  {M : ℕ} {a : ℝ} {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
  {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
  {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)}

/-- The two heat jet bounds of `LimitRowHeatJetOnCompactStatement` at a point `θ` of the
limit, for the row `k`, the heat solutions `u` and the constant `B`: `|Δ uₖ| ≤ B` and
`|d_x uₖ(v)| ≤ B |v|_g` at `x = D.map k θ`, time `Tₖ + t(θ)`. -/
def LimitRowHeatJetAt (D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat id)
    (u : ∀ m, ℝ → (Z (φ m)).M → ℝ) (k : ℕ) (θ : R.flow.SpaceTime) (B : ℝ) : Prop :=
  |sliceLaplacian (Z (φ k)).S.base.metric ((Z (φ k)).T + (θ.time : ℝ))
      (u k ((Z (φ k)).T + (θ.time : ℝ))) (D.map k θ)| ≤ B ∧
    ∀ v : TangentSpace 𝓘(ℝ, E) (D.map k θ),
      |mvfderiv 𝓘(ℝ, E) (u k ((Z (φ k)).T + (θ.time : ℝ))) (D.map k θ) v| ≤
      B * Real.sqrt (((Z (φ k)).S.base.metric ((Z (φ k)).T + (θ.time : ℝ))).inner
        (D.map k θ) v v)

/-- The heat jet bounds are monotone in the constant. -/
theorem LimitRowHeatJetAt.mono {D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat id}
    {u : ∀ m, ℝ → (Z (φ m)).M → ℝ} {k : ℕ} {θ : R.flow.SpaceTime} {B B' : ℝ}
    (h : LimitRowHeatJetAt D u k θ B) (hB : B ≤ B') : LimitRowHeatJetAt D u k θ B' :=
  ⟨h.1.trans hB, fun v => (h.2 v).trans (mul_le_mul_of_nonneg_right hB (Real.sqrt_nonneg _))⟩

end Glued

/-! ## The child and the assembly -/

variable (E) in
/-- **Child (J-heat-ball): the heat jet on a coordinate ball.** In the setting of
`LimitRowHeatJetOnCompactStatement` (eventually smooth heat solutions `u`, `C⁰`-bounded on
compacta of `ℛ*` along the glued maps `D`), for a regular chart `c`, an atlas chart `c'` and a
ball `B(w, 2ε)` in the chart region of `ℛ*`, there is `B` with, eventually in `k`, the two
heat jet bounds `LimitRowHeatJetAt D u k θ B` at every chart point `θ = c(c'⁻¹ z, σ)`,
`(σ, z) ∈ B̄(w, ε)`.

*Why true (route, as `limitRowKernelJetChartBall` with the chart gradient in place of the
`C¹` convergence).* Let `Ψ_k = lrstRead (D.map k) p_k c c'` and `f_k(σ, z) = u_k(T_k + σ,
Ψ_k(σ, z))`.
1. *Chart `C¹` bound.* `limitRowHeatChartGrad` (`LimitRowHeatChartGradProof.lean`) bounds
   `‖Df_k‖ ≤ C₁` eventually on a compact chart box around `B̄(w, ε)` (the reads there are those
   of `stChartWindowPoint` on a window `[a', b'] ⊆ interior c.times ∩ (a, 0)`). It is stated for
   `LimitRowSpacetimeMapsAlong''` maps, but its proof and the `lrhcg_*` lemmas read only
   `LimitRowSpacetimeMapsAlong'` fields (`point_tendsto` occurs in none of the
   `LimitRowHeatChart*` files), so its `'` sibling is the same proof.
2. *Chain rule.* As `LimitRow.fderiv_kernelRead`, with the joint smoothness of `u_k` at the
   interior time `T_k + σ` in place of `KernelSmoothOn.contMDiffOn_fixed_pole`:
   `Df_k(τ, v) = τ ∂_t u_k + d_x u_k(dΨ_k(τ, v))`.
3. *Transfer.* `chartLower` gives `λ |v|² ≤ g(d_zΨ_k v, d_zΨ_k v)`, so `d_zΨ_k` is invertible
   (`wcf_isInvertible_of_coercive`, `dim_eq`) and `|d_x u_k(v)| ≤ C₁ λ^{-1/2} |v|_g`;
   `chartField` with `δ = 1` gives `X` with `dΨ_k(1, X) = 0`, `|X| ≤ 1`, so by the heat
   equation at the interior time (`HasDerivWithinAt` on `Icc` at an interior point)
   `|Δ u_k| = |∂_t u_k| = |Df_k(1, X)| ≤ 2 C₁`. No second chart derivative is needed.

*Refute check.* Static flat rows with `D` the identity and `u` a linear coordinate: `Δu = 0`,
`|du| = 1`. The child is the special case of the parent at `Q` = the chart image of
`B̄(w, ε)`, a compact subset of `ℛ*`. -/
def LimitRowHeatJetChartBallStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
    IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ), a < 0 →
    (∀ k, (Z (φ (k + M))).shiftStart < a) →
    Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
    ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
      (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
      (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
      (D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat id)
      (u : ∀ m, ℝ → (Z (φ m)).M → ℝ),
    (∀ᶠ m in atTop, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (u m))
      (Icc ((Z (φ m)).T + a) (Z (φ m)).T ×ˢ univ)) →
    (∀ᶠ m in atTop, ∀ s ∈ Icc ((Z (φ m)).T + a) (Z (φ m)).T, ∀ x,
      HasDerivWithinAt (fun s => u m s x) (sliceLaplacian (Z (φ m)).S.base.metric s (u m s) x)
        (Icc ((Z (φ m)).T + a) (Z (φ m)).T) s) →
    (∀ S : Set R.flow.SpaceTime, IsCompact S → S ⊆ limitRowStar Z φ R C M a hI hIn hcompat →
      ∃ Cb : ℝ, ∀ᶠ m in atTop, ∀ x ∈ S,
        |u m ((Z (φ m)).T + (x.time : ℝ)) (D.map m x)| ≤ Cb) →
    ∀ (c : R.flow.RegularChart)
      (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))),
    c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier →
    ∀ (w : ℝ × EuclideanSpace ℝ (Fin c.dim)) (ε : ℝ), 0 < ε →
    Metric.ball w (2 * ε) ⊆ lrstChartRegion₀ c c' (limitRowStar Z φ R C M a hI hIn hcompat) →
    ∃ B : ℝ, ∀ᶠ k in atTop, ∀ q ∈ Metric.closedBall w ε, ∀ hq : q.1 ∈ c.times,
      LimitRowHeatJetAt D u k (c.toSpaceTime (c'.symm q.2, ⟨q.1, hq⟩)) B

/-- **(J-heat) over the coordinate-ball child.** See the module docstring. -/
theorem limitRowHeatJetOnCompact_of_children
    (hB : LimitRowHeatJetChartBallStatement.{u} E) :
    LimitRowHeatJetOnCompactStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M ha hlt hS hI hIn hcompat D u hsm hheat hC0 Q hQc hQs
  have hR : R.times = Iic 0 := hZ.2.1
  have hSo := isOpen_limitRowStar hR hS hI hIn hcompat
  have hkey : ∀ t : ℝ, t < 0 → R.times ∈ 𝓝 t := fun t ht => by
    rw [hR]
    exact Iic_mem_nhds ht
  obtain ⟨B₀, hB₀⟩ := limitRowKernelJet_of_local hQc
    (P := fun k θ B => LimitRowHeatJetAt D u k θ B)
    (fun _ _ _ _ hBB' h => LimitRowHeatJetAt.mono h hBB') fun θ hθ => by
      have hθs := hQs hθ
      have hθ0 : (θ.time : ℝ) < 0 := by
        obtain ⟨hsw, -⟩ := hθs
        exact hsw.2
      obtain ⟨c, y, hs, hint, hcy⟩ := MetricFlow.exists_regularChart_interior
        (D.star_subset_regular hθs) (hkey _ hθ0)
      have hc' : chartAt (EuclideanSpace ℝ (Fin c.dim)) y ∈
          atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier := chart_mem_atlas _ y
      set c' := chartAt (EuclideanSpace ℝ (Fin c.dim)) y with hc'def
      have hy : y ∈ c'.source := mem_chart_source _ y
      have hwreg : ((θ.time : ℝ), c' y) ∈
          lrstChartRegion₀ c c' (limitRowStar Z φ R C M a hI hIn hcompat) := by
        refine ⟨hint, c'.map_source hy, fun h => ?_⟩
        change c.toSpaceTime (c'.symm (c' y), ⟨(θ.time : ℝ), h⟩) ∈
          limitRowStar Z φ R C M a hI hIn hcompat
        rw [c'.left_inv hy, show c.toSpaceTime (y, ⟨(θ.time : ℝ), h⟩) = θ from hcy]
        exact hθs
      obtain ⟨r, hr, hrb⟩ := Metric.isOpen_iff.1 (isOpen_lrstChartRegion₀ c c' hSo) _ hwreg
      have hball : Metric.ball ((θ.time : ℝ), c' y) (2 * (r / 2)) ⊆
          lrstChartRegion₀ c c' (limitRowStar Z φ R C M a hI hIn hcompat) := by
        rwa [show 2 * (r / 2) = r by ring]
      obtain ⟨B, hB'⟩ := hB Y Z hlim φ R C hZ a M ha hlt hS hI hIn hcompat D u hsm hheat hC0
        c c' hc' _ (r / 2) (half_pos hr) hball
      set S : Set (c.Carrier × c.times) := (c'.source ×ˢ univ) ∩
        (fun p : c.Carrier × c.times => ((p.2 : ℝ), c' p.1)) ⁻¹'
          Metric.ball ((θ.time : ℝ), c' y) (r / 2) with hSdef
      have hSopen : IsOpen S := by
        have hcont : ContinuousOn (fun p : c.Carrier × c.times => ((p.2 : ℝ), c' p.1))
            (c'.source ×ˢ univ) :=
          (continuous_subtype_val.comp continuous_snd).continuousOn.prodMk
            (c'.continuousOn.comp continuous_fst.continuousOn fun p hp => hp.1)
        exact hcont.isOpen_inter_preimage (c'.open_source.prod isOpen_univ) Metric.isOpen_ball
      have hθS : (y, (⟨θ.time, hs⟩ : c.times)) ∈ S :=
        ⟨⟨hy, mem_univ _⟩, Metric.mem_ball_self (half_pos hr)⟩
      refine ⟨c.toSpaceTime '' S,
        (c.isOpenEmbedding_toSpaceTime.isOpenMap S hSopen).mem_nhds ⟨_, hθS, hcy⟩, B, ?_⟩
      filter_upwards [hB'] with k hk
      rintro _ ⟨⟨y', τ⟩, ⟨⟨hy', -⟩, hτ⟩, rfl⟩
      have h := hk ((τ : ℝ), c' y') (Metric.ball_subset_closedBall hτ) τ.2
      simp only [c'.left_inv hy'] at h
      exact h
  exact ⟨B₀, hB₀⟩


/-! ## The chart-ball child over a chart gradient bound -/

/-- **The chain rule for a heat solution read along a space-time map.** For `Ψ : ℝ × ℝ^d → M`
into a row, differentiable at `q`, and `u₀` differentiable at `(T + q.1, Ψ q)` with time
derivative `r` there, the read `q' ↦ u₀(T + q'.1, Ψ q')` is differentiable at `q` with
derivative `(τ, v) ↦ τ r + d_x u₀(dΨ_q(τ, v))`. -/
theorem LimitRow.fderiv_heatRead {Y : ℝ} (Z₀ : LimitRow.{u} E Y) (u₀ : ℝ → Z₀.M → ℝ) {d : ℕ}
    {Ψ : ℝ × EuclideanSpace ℝ (Fin d) → Z₀.M} {q : ℝ × EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hΨ : MDifferentiableAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) Ψ q)
    (hu : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) (Function.uncurry u₀)
      (Z₀.T + q.1, Ψ q))
    (hr : HasDerivAt (fun s => u₀ s (Ψ q)) r (Z₀.T + q.1)) :
    DifferentiableAt ℝ (fun q' : ℝ × EuclideanSpace ℝ (Fin d) => u₀ (Z₀.T + q'.1) (Ψ q')) q ∧
      ∀ (τ : ℝ) (v : EuclideanSpace ℝ (Fin d)),
        fderiv ℝ (fun q' : ℝ × EuclideanSpace ℝ (Fin d) => u₀ (Z₀.T + q'.1) (Ψ q')) q (τ, v) =
          τ * r + mvfderiv 𝓘(ℝ, E) (u₀ (Z₀.T + q.1)) (Ψ q)
            (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) Ψ q (τ, v)) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, ℝ)
      (fun q' : ℝ × EuclideanSpace ℝ (Fin d) => Z₀.T + q'.1) q
      (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))) :=
    hasMFDerivAt_iff_hasFDerivAt.2 (hasFDerivAt_fst.const_add Z₀.T)
  have hcomp := hu.hasMFDerivAt.comp q (h1.prodMk hΨ.hasMFDerivAt)
  have hF : HasFDerivAt (fun q' : ℝ × EuclideanSpace ℝ (Fin d) =>
      u₀ (Z₀.T + q'.1) (Ψ q')) _ q :=
    hasMFDerivAt_iff_hasFDerivAt.1 hcomp
  refine ⟨hF.differentiableAt, fun τ v => ?_⟩
  have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s => u₀ s (Ψ q)) (Z₀.T + q.1) τ = τ * r := by
    rw [(hasMFDerivAt_iff_hasFDerivAt.2 hr.hasFDerivAt).mfderiv]
    exact rfl
  have hm : mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, ℝ)
      (fun q' : ℝ × EuclideanSpace ℝ (Fin d) => u₀ (Z₀.T + q'.1) (Ψ q')) q = _ :=
    hcomp.mfderiv
  have hfm : fderiv ℝ (fun q' : ℝ × EuclideanSpace ℝ (Fin d) =>
        u₀ (Z₀.T + q'.1) (Ψ q')) q (τ, v) =
      mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, ℝ)
        (fun q' : ℝ × EuclideanSpace ℝ (Fin d) => u₀ (Z₀.T + q'.1) (Ψ q')) q (τ, v) := by
    rw [mfderiv_eq_fderiv]
    rfl
  rw [hfm, hm]
  change mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) (Function.uncurry u₀) (Z₀.T + q.1, Ψ q)
      ((τ : ℝ), mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) Ψ q (τ, v)) = _
  refine (mfderiv_prod_eq_add_apply hu).trans ?_
  exact congrArg₂ (· + ·) h2 rfl

variable (E) in
/-- **Child (J-heat-grad): the chart gradient of the heat reads on a coordinate ball.** In the
setting of `LimitRowHeatJetChartBallStatement`, the space-time chart reads
`f_k(σ, z) = u_k(T_k + σ, Ψ_k(σ, z))`, `Ψ_k = lrstRead (D.map k) p_k c c'`, have eventually
bounded differential on `B̄(w, ε)`.

*Why true.* This is `limitRowHeatChartGrad` (proved, `LimitRowHeatChartGradProof.lean`) for `'`
maps and in the coordinates `(σ, z)` instead of `(z, s)`: its proof (the drift parabolic family
of the reads, `lrhcg_*`, and the interior estimate `driftParabolicJetFromSup`) reads no
`point_tendsto` (the field occurs in none of the `LimitRowHeatChart*` files), and on the open
time window of `B(w, 2ε)` the read of `stChartWindowPoint` is the genuine chart read, which is
`f_k` after the swap `(σ, z) ↦ (z, σ)`. *Refute check:* static flat rows, identity maps, `u` a
linear coordinate: `‖Df_k‖ = 1`. Without the `C⁰` hypothesis it fails (`u_k = k ℓ`). -/
def LimitRowHeatChartReadGradStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
    IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ), a < 0 →
    (∀ k, (Z (φ (k + M))).shiftStart < a) →
    Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
    ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
      (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
      (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
      (D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat id)
      (u : ∀ m, ℝ → (Z (φ m)).M → ℝ),
    (∀ᶠ m in atTop, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (u m))
      (Icc ((Z (φ m)).T + a) (Z (φ m)).T ×ˢ univ)) →
    (∀ᶠ m in atTop, ∀ s ∈ Icc ((Z (φ m)).T + a) (Z (φ m)).T, ∀ x,
      HasDerivWithinAt (fun s => u m s x) (sliceLaplacian (Z (φ m)).S.base.metric s (u m s) x)
        (Icc ((Z (φ m)).T + a) (Z (φ m)).T) s) →
    (∀ S : Set R.flow.SpaceTime, IsCompact S → S ⊆ limitRowStar Z φ R C M a hI hIn hcompat →
      ∃ Cb : ℝ, ∀ᶠ m in atTop, ∀ x ∈ S,
        |u m ((Z (φ m)).T + (x.time : ℝ)) (D.map m x)| ≤ Cb) →
    ∀ (c : R.flow.RegularChart)
      (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))),
    c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier →
    ∀ (w : ℝ × EuclideanSpace ℝ (Fin c.dim)) (ε : ℝ), 0 < ε →
    Metric.ball w (2 * ε) ⊆ lrstChartRegion₀ c c' (limitRowStar Z φ R C M a hI hIn hcompat) →
    ∃ C₁ : ℝ, ∀ᶠ k in atTop, ∀ q ∈ Metric.closedBall w ε,
      ‖fderiv ℝ (fun q' : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
        u k ((Z (φ k)).T + q'.1) (lrstRead (D.map k) (Z (φ k)).p c c' q')) q‖ ≤ C₁

/-- **(J-heat-ball) over the chart gradient (J-heat-grad).** See
`LimitRowHeatJetChartBallStatement`: the chain rule `LimitRow.fderiv_heatRead`, the coercivity
`chartLower` (spatial differential) and the chart field `chartField` with the heat equation
(`Δ u = ∂ₜ u = Df_k(1, X)`). -/
theorem limitRowHeatJetChartBall_of_grad (hgrad : LimitRowHeatChartReadGradStatement.{u} E) :
    LimitRowHeatJetChartBallStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M ha hlt hS hI hIn hcompat D u hsm hheat hC0 c c' hc' w ε hε
    hball
  classical
  obtain ⟨C₁, hC₁⟩ := hgrad Y Z hlim φ R C hZ a M ha hlt hS hI hIn hcompat D u hsm hheat hC0
    c c' hc' w ε hε hball
  have htw : ∀ s : ℝ, |s - w.1| < 2 * ε → s ∈ interior c.times ∧ s ∈ Ioo a 0 := by
    intro s hs
    have hb : (s, w.2) ∈ Metric.ball w (2 * ε) := by
      rw [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq]
      exact max_lt hs (by linarith)
    have hr := hball hb
    refine ⟨hr.1, ?_⟩
    obtain ⟨hsw, -⟩ := hr.2.2 (interior_subset hr.1)
    exact hsw
  have hw : w ∈ lrstChartRegion₀ c c' (limitRowStar Z φ R C M a hI hIn hcompat) :=
    hball (Metric.mem_ball_self (by linarith))
  have hwt : w.1 ∈ c.times := interior_subset hw.1
  have hd : c.dim = Module.finrank ℝ E := D.dim_eq c (c'.symm w.2, ⟨w.1, hwt⟩) (hw.2.2 hwt)
  obtain ⟨lam, hlam, k₀, hlower⟩ := D.chartLower c hc' w hε hball
  have hfield := D.chartField c hc' w hε hball one_pos
  set B : ℝ := max |C₁| (|C₁| / Real.sqrt lam) with hBdef
  refine ⟨B, ?_⟩
  filter_upwards [eventually_ge_atTop k₀, eventually_ge_atTop M, hfield, hC₁, hsm, hheat]
    with k hk0 hkM hX hk1 hsmk hheatk
  obtain ⟨X, -, -, hXq⟩ := hX
  rintro ⟨σ, z⟩ hq hσ
  change σ ∈ c.times at hσ
  set Ψ : ℝ × EuclideanSpace ℝ (Fin c.dim) → (Z (φ k)).M :=
    lrstRead (D.map k) (Z (φ k)).p c c' with hΨdef
  have hXn : ‖X (σ, z)‖ ≤ 1 := (hXq (σ, z) hq).1
  have hΨd : MDifferentiableAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) 𝓘(ℝ, E) Ψ (σ, z) :=
    (hXq (σ, z) hq).2.1
  have hX0 : mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) 𝓘(ℝ, E) Ψ (σ, z)
      ((1 : ℝ), X (σ, z)) = 0 := (hXq (σ, z) hq).2.2
  set x₀ : (Z (φ k)).M := D.map k (c.toSpaceTime (c'.symm z, ⟨σ, hσ⟩)) with hx₀
  have hθ : Ψ (σ, z) = x₀ := by
    simp only [hΨdef, hx₀, lrstRead, hσ, ↓reduceDIte]
    rfl
  have hσw : |σ - w.1| < 2 * ε := by
    have h1 := Metric.mem_closedBall.1 hq
    rw [Prod.dist_eq] at h1
    have h2 := (le_max_left _ _).trans h1
    rw [Real.dist_eq] at h2
    exact h2.trans_lt (by linarith)
  have hσa := (htw σ hσw).2
  have hTi : (Z (φ k)).T + σ ∈ Ioo ((Z (φ k)).T + a) (Z (φ k)).T :=
    ⟨by linarith [hσa.1], by linarith [hσa.2]⟩
  have hnhds : Icc ((Z (φ k)).T + a) (Z (φ k)).T ∈ 𝓝 ((Z (φ k)).T + σ) :=
    Icc_mem_nhds hTi.1 hTi.2
  have hud : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) (Function.uncurry (u k))
      ((Z (φ k)).T + σ, Ψ (σ, z)) :=
    (hsmk.contMDiffAt (prod_mem_nhds hnhds univ_mem)).mdifferentiableAt (by simp)
  have hr : HasDerivAt (fun s => u k s (Ψ (σ, z)))
      (sliceLaplacian (Z (φ k)).S.base.metric ((Z (φ k)).T + σ) (u k ((Z (φ k)).T + σ))
        (Ψ (σ, z))) ((Z (φ k)).T + σ) :=
    (hheatk _ (Ioo_subset_Icc_self hTi) _).hasDerivAt hnhds
  obtain ⟨-, hGf⟩ := (Z (φ k)).fderiv_heatRead (u k) (q := (σ, z)) hΨd hud hr
  have hDG : ‖fderiv ℝ (fun q' : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
      u k ((Z (φ k)).T + q'.1) (Ψ q')) (σ, z)‖ ≤ |C₁| := (hk1 _ hq).trans (le_abs_self _)
  have hB1 : |C₁| ≤ B := le_max_left _ _
  have hB2 : |C₁| / Real.sqrt lam ≤ B := le_max_right _ _
  refine ⟨?_, ?_⟩
  · -- the Laplacian, through the heat equation and the chart field
    have h1 := hGf 1 (X (σ, z))
    rw [hX0, map_zero, one_mul, add_zero, hθ] at h1
    have hn : ‖((1 : ℝ), X (σ, z))‖ ≤ 1 := by
      rw [Prod.norm_def]
      exact max_le (by simp) hXn
    have h2 := (fderiv ℝ (fun q' : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
      u k ((Z (φ k)).T + q'.1) (Ψ q')) (σ, z)).le_opNorm ((1 : ℝ), X (σ, z))
    rw [h1, Real.norm_eq_abs] at h2
    change |sliceLaplacian (Z (φ k)).S.base.metric ((Z (φ k)).T + σ)
      (u k ((Z (φ k)).T + σ)) x₀| ≤ B
    refine (h2.trans ?_).trans hB1
    calc _ ≤ |C₁| * 1 := mul_le_mul hDG hn (norm_nonneg _) (abs_nonneg _)
      _ = |C₁| := mul_one _
  · -- the spatial differential, through the coercivity
    set L : EuclideanSpace ℝ (Fin c.dim) →L[ℝ] E :=
      mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (lrstSliceRead (D.map k) c c' σ hσ) z with hLdef
    have hsl : lrstSliceRead (D.map k) c c' σ hσ =ᶠ[𝓝 z] Ψ ∘ fun z' => (σ, z') :=
      Filter.Eventually.of_forall fun z' => by
        simp only [Function.comp, hΨdef, lrstRead, hσ, ↓reduceDIte]
    have hincl : HasMFDerivAt (𝓡 c.dim) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim))
        (fun z' : EuclideanSpace ℝ (Fin c.dim) => (σ, z')) z
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin c.dim))) :=
      hasMFDerivAt_iff_hasFDerivAt.2 (hasFDerivAt_prodMk_right σ z)
    have hLm := (hΨd.hasMFDerivAt.comp z hincl).congr_of_eventuallyEq_abuse hsl
    have hLu : ∀ v, L v = mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) 𝓘(ℝ, E) Ψ (σ, z)
        ((0 : ℝ), v) := fun v => congrArg (fun T => T v) hLm.mfderiv
    have hlow : ∀ v, lam * ‖v‖ ^ 2 ≤ ((Z (φ k)).S.base.metric ((Z (φ k)).T + σ)).inner
        x₀ (L v) (L v) := fun v =>
      hlower k hk0 (σ, z) (Metric.closedBall_subset_closedBall (by linarith) hq) hσ v
    have hinj : Function.Injective (L : EuclideanSpace ℝ (Fin c.dim) →ₗ[ℝ] E) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv
      have h1 := hlow v
      have h0 : @Eq (TangentSpace 𝓘(ℝ, E) x₀) (L v) 0 := hv
      have h3 : ((Z (φ k)).S.base.metric ((Z (φ k)).T + σ)).inner x₀ (L v) (L v) = 0 := by
        simp [h0]
      rw [h3] at h1
      have h2 : ‖v‖ ^ 2 ≤ 0 := by nlinarith
      exact norm_eq_zero.1 (pow_eq_zero_iff (n := 2) two_ne_zero |>.1
        (le_antisymm h2 (sq_nonneg _)))
    have hsurj : Function.Surjective (L : EuclideanSpace ℝ (Fin c.dim) →ₗ[ℝ] E) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [finrank_euclideanSpace_fin, hd])).1 hinj
    have hkey : ∀ v, |mvfderiv 𝓘(ℝ, E) (u k ((Z (φ k)).T + σ)) x₀ (L v)| ≤
        B * Real.sqrt (((Z (φ k)).S.base.metric ((Z (φ k)).T + σ)).inner x₀ (L v) (L v)) := by
      intro v
      have h1 := hGf 0 v
      rw [zero_mul, zero_add, ← hLu, hθ] at h1
      rw [← h1]
      have h2 := (fderiv ℝ (fun q' : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
        u k ((Z (φ k)).T + q'.1) (Ψ q')) (σ, z)).le_opNorm ((0 : ℝ), v)
      rw [Real.norm_eq_abs] at h2
      have hn : ‖((0 : ℝ), v)‖ = ‖v‖ := by
        rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
      rw [hn] at h2
      set g2 := ((Z (φ k)).S.base.metric ((Z (φ k)).T + σ)).inner x₀ (L v) (L v) with hg2
      have hsq : Real.sqrt lam * ‖v‖ ≤ Real.sqrt g2 := by
        rw [← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul hlam.le]
        exact Real.sqrt_le_sqrt (hlow v)
      have hsl0 : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam
      have hv : ‖v‖ ≤ Real.sqrt g2 / Real.sqrt lam := by
        rw [le_div_iff₀ hsl0]
        linarith
      calc _ ≤ _ := h2
        _ ≤ |C₁| * (Real.sqrt g2 / Real.sqrt lam) :=
          mul_le_mul hDG hv (norm_nonneg _) (abs_nonneg _)
        _ = |C₁| / Real.sqrt lam * Real.sqrt g2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hB2 (Real.sqrt_nonneg _)
    intro v
    obtain ⟨v', hv'⟩ := hsurj v
    have h := hkey v'
    have hv'' : L v' = v := hv'
    rw [hv''] at h
    exact h

/-- **(J-heat) over the chart gradient child.** -/
theorem limitRowHeatJetOnCompact_of_grad (hgrad : LimitRowHeatChartReadGradStatement.{u} E) :
    LimitRowHeatJetOnCompactStatement.{u} E :=
  limitRowHeatJetOnCompact_of_children (limitRowHeatJetChartBall_of_grad hgrad)

end RicciFlow.Bamler.Structure
