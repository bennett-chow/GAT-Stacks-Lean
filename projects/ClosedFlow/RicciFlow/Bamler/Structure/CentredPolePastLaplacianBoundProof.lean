/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredFlatCoreGramPoleProof
import RicciFlow.Bamler.Structure.CentredFlatCorePStarProof
import RicciFlow.Bamler.Structure.CentredPolePStarLinearBoundProof
import RicciFlow.Bamler.Regularity.CurvatureRadius
import RicciFlow.Geometry.Flow.RicciFlow.LocalDistortion
import RicciFlow.Geometry.Flow.RicciFlow.LocalHeatBarrier
import RicciFlow.Geometry.Flow.RicciFlow.ChartComparisonTime

/-! # A2d-bound: the Laplacian of the centred coordinates along the pole worldline

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`
(TeX lines 7128–7129). `centredPolePastLaplacianBound_of_interior` proves
`CentredPolePastLaplacianBoundStatement` (`CentredFlatCoreGramPoleProof.lean`) over one generic
child, `CaloricLaplacianInteriorBoundStatement`: interior parabolic estimates for a solution of
`∂ₜ u = Δ_{g(t)} u` on a Ricci flow with `r_Rm(p, T) ≥ 1`.

* **Sup bound on a time-`T` ball** (`ClosedUnitRicciSource.mem_pstar_of_curvatureRadius`).
  If `r_Rm(p, T) ≥ 1`, then `|Ric| ≤ 4 n² = 64` on `B(p, T, 1/2) × [T - 1/4, T + 1/4]`; for
  `d_T(p, x) ≤ 1/4` the sharp local ball containment (`ball_subset_of_local_ricci_norm`) gives
  `B(x, τ, e⁻⁸/4) ⊆ B(x, T, 1/4)` for `|τ - T| ≤ 1/8`, so the generic transport
  `mem_kernelParabolicNeighborhood_of_local_ricci` puts `(x, t)`, `|t - T| ≤ 1/8`, into the fixed
  neighbourhood `P*(p, T; Λ*, 1/8, 1/8)`. The proved `centredPolePStarLinearBound`
  (`Lem_splitting_map_HE_control_beyond`, TeX l.6454) then bounds `|Yⱼ|` there, uniformly in `i`.
* **Interior estimate** (the child). With `K = C₀ (1 + Λ*)` the child bounds
  `|Δ_{g(s)} Yⱼ(s)|(pᵢ) ≤ C K` for `s ∈ [zᵢ - 1/16, zᵢ]`.

No chart, `hCharts`, Prop 17.3, Cor 17.2, Nash-transfer or `WorkingAssumptionStatement` input is
used (the latter is only a binder of the frozen statement).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The generic child -/

variable (E) in
/-- **Child: interior Laplacian bound for caloric functions under `r_Rm ≥ 1`.** There is a
constant `C` (depending only on `n = dim E`) such that: for a Ricci flow `S` on a closed
`n`-manifold, regular on `[T - 1, T + 1]`, with `r_Rm(p, T) ≥ 1`, and a function `u` smooth on
`[a, b] × M` (`a ≤ T - 1/8`, `T ≤ b`) solving `∂ₜ u = Δ_{g(t)} u` there, if `|u| ≤ K` on
`{(x, s) : s ∈ [T - 1/8, T], d_T(p, x) ≤ 1/4}`, then `|Δ_{g(s)} u(s)|(p) ≤ C K` for
`s ∈ [T - 1/16, T]`.

*Why true.* `r_Rm(p, T) ≥ 1` gives `|Rm| ≤ 1` on `B(p, T, 1) × [T - 1, T + 1]`, hence
`|Ric| ≤ n²` there and, by distance distortion on `B(p, T, 1)`, `B(p, s, ρ) ⊆ B(p, T, 1/4)` for
`|s - T| ≤ 1/8` with `ρ = e^{-n²/8}/4`. So for `s ∈ [T - 1/16, T]` the backward parabolic
cylinder `B(p, s, ρ) × [s - ρ², s]` lies in the region where `|u| ≤ K` and `|Rm| ≤ 1`; Shi's
local derivative estimates bound `∇Rm` on the half cylinder, and the standard interior
(Bernstein / Schauder) estimates for the heat equation on a Ricci flow with bounded
curvature (e.g. Chow et al., *The Ricci Flow: Techniques and Applications*, Part II, Ch. 14,
local derivative estimates; Bamler III uses them at TeX l.7128–7129) give
`|∇² u|(p, s) ≤ C(n) K`, hence `|Δu|(p, s) ≤ √n C(n) K`. The estimates are backward in time, so
the top time `s = T` is allowed.

*Strictly smaller than A2d-bound.* A single flow and a single function: no sequence, no
splitting map, no entropy, no `P*`-neighbourhood. The row-regularity binder covers its whole
time window `[T - 1, T + 1]`. -/
def CaloricLaplacianInteriorBoundStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∃ C : ℝ,
  ∀ (N : Type u) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    [T2Space N] [CompactSpace N] (D : RealTimeInterval)
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := N) D), IsSolutionOn S →
  ∀ (T a b K : ℝ) (p : N) (u : ℝ → N → ℝ),
    Icc (T - 1) (T + 1) ⊆ D.regular → ENNReal.ofReal 1 ≤ curvatureRadius S p T →
    a ≤ T - 1 / 8 → T ≤ b →
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (Icc a b ×ˢ univ) →
    (∀ s ∈ Icc a b, ∀ x, HasDerivWithinAt (fun s => u s x)
      (sliceLaplacian S.base.metric s (u s) x) (Icc a b) s) →
    (∀ s ∈ Icc (T - 1 / 8) T, ∀ x,
      riemannianEDistOf (S.base.metric T) p x ≤ ENNReal.ofReal (1 / 4) → |u s x| ≤ K) →
    ∀ s ∈ Icc (T - 1 / 16) T, |sliceLaplacian S.base.metric s (u s) p| ≤ C * K

/-! ## The Ricci bound from the curvature radius -/

section Core

variable {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N]

/-- An admissible curvature radius `ε/2` bounds `|Ric| ≤ n² |Rm| ≤ 4 n² ε⁻²` on its own
cylinder (the form of `sqrt_ricci_le_of_isCurvatureRadius` in `Thm1560RowPStarRadiusProof`). -/
theorem sqrt_ricci_le_of_isCurvatureRadius_lap {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := N) D) {x₀ : N} {t₀ ε : ℝ}
    (hrad : IsCurvatureRadius S x₀ t₀ (ε / 2)) {s : ℝ} (hs : s ∈ D.carrier)
    (hst : |s - t₀| ≤ (ε / 2) ^ 2) {y : N}
    (hy : riemannianEDistOf (S.base.metric t₀) x₀ y < ENNReal.ofReal (ε / 2)) :
    Real.sqrt (normSq0S (S.base.metric s) y 2 (S.ricciAt s y)) ≤
      4 * (Module.finrank ℝ E : ℝ) ^ 2 / ε ^ 2 := by
  have h := hrad.2 s hs hst y hy
  have h3 : Real.sqrt (normSq0S (S.base.metric s) y 2 (S.ricciAt s y)) ≤
      (Module.finrank ℝ E : ℝ) ^ 2 *
        Real.sqrt (normSq0S (S.base.metric s) y 4 (S.base.rm04 s y)) :=
    RicciFlow.Geometry.ChartCutoff.sqrt_normSq0S_ricciAt_le_curvDerivNorm S.base.metric D s y
  have he : (ε / 2)⁻¹ ^ 2 = 4 / ε ^ 2 := by
    rw [inv_pow, div_pow]
    field_simp
    norm_num
  rw [he] at h
  calc
    _ ≤ _ := h3
    _ ≤ (Module.finrank ℝ E : ℝ) ^ 2 * (4 / ε ^ 2) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

end Core

/-! ## Time-`T` balls lie in a fixed `P*`-neighbourhood -/

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- The time-`τ` ball radius `e⁻⁸/4` on which `|Ric| ≤ 64` is guaranteed. -/
def lapBoundBallRadius : ℝ := Real.exp (-(64 * (1 / 8))) * (1 / 4)

theorem lapBoundBallRadius_pos : 0 < lapBoundBallRadius := by
  unfold lapBoundBallRadius
  positivity

/-- The fixed `P*` radius `1/4 + C(e⁻⁸/4, 64) + 1`. -/
def lapBoundPStarRadius : ℝ≥0 :=
  (1 / 4 + pstarWindowConstant 4 lapBoundBallRadius 64 + 1).toNNReal

/-- **Time-`T` balls in `P*` under `r_Rm(p, T) ≥ 1`.** On a source regular on `[T - 1, T + 1]`
with its kernel covering it, every `(x, t)` with `d_T(p, x) ≤ 1/4` and `|t - T| ≤ 1/8` lies in
`P*(p, T; Λ*, 1/8, 1/8)`, `Λ* = lapBoundPStarRadius`. -/
theorem ClosedUnitRicciSource.mem_pstar_of_curvatureRadius (hdim : Module.finrank ℝ E = 4)
    (X : ClosedUnitRicciSource.{u} E) {T : ℝ}
    (hreg : Icc (T - 1) (T + 1) ⊆ X.domain.regular)
    (ha : X.kernelStart ≤ T - 1) (hb : T + 1 ≤ X.time) {p x : X.data.M}
    (hrad : ENNReal.ofReal 1 ≤ curvatureRadius X.data.S p T)
    (hx : riemannianEDistOf (X.data.S.base.metric T) p x ≤ ENNReal.ofReal (1 / 4))
    {t : ℝ} (ht : t ∈ Icc (T - 1 / 8) (T + 1 / 8)) :
    (x, t) ∈ kernelParabolicNeighborhood X.isKernel (p, T) lapBoundPStarRadius (1 / 8)
      (1 / 8) := by
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  have hcar : Icc (T - 1) (T + 1) ⊆ X.domain.carrier := hreg.trans X.domain.regular_subset
  have hrad' : IsCurvatureRadius X.data.S p T ((1 : ℝ) / 2) :=
    isCurvatureRadius_of_lt X.data.S (r := (1 : ℝ) / 2) (by norm_num)
      (lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by norm_num)) hrad)
  have hn : (4 : ℝ) * (Module.finrank ℝ E : ℝ) ^ 2 / (1 : ℝ) ^ 2 = 64 := by
    rw [hdim]
    norm_num
  have h14 : ((1 : ℝ) / 2) ^ 2 = 1 / 4 := by norm_num
  have hRicT : ∀ r ∈ Icc (T - 1 / 8) (T + 1 / 8), ∀ y,
      riemannianEDistOf (X.data.S.base.metric T) x y < ENNReal.ofReal (1 / 4) →
        Real.sqrt (normSq0S (X.data.S.base.metric r) y 2 (X.data.S.ricciAt r y)) ≤ 64 := by
    intro r hr y hy
    have hpy : riemannianEDistOf (X.data.S.base.metric T) p y < ENNReal.ofReal ((1 : ℝ) / 2) :=
      calc riemannianEDistOf (X.data.S.base.metric T) p y
          ≤ riemannianEDistOf (X.data.S.base.metric T) p x +
              riemannianEDistOf (X.data.S.base.metric T) x y :=
            DifferentialGeometry.Toponogov.riemannianEDistOf_triangle _ p x y
        _ < ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) :=
            ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hx) hx hy
        _ = ENNReal.ofReal ((1 : ℝ) / 2) := by
            rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
            norm_num
    have hst : |r - T| ≤ ((1 : ℝ) / 2) ^ 2 := by
      rw [h14, abs_le]
      constructor <;> linarith [hr.1, hr.2]
    have h := sqrt_ricci_le_of_isCurvatureRadius_lap X.data.S (ε := 1) hrad'
      (hcar ⟨by linarith [hr.1], by linarith [hr.2]⟩) hst hpy
    exact h.trans hn.le
  have hslab : Icc (T - 1 / 8) (T + 1 / 8) ⊆ X.domain.carrier :=
    fun r hr => hcar ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hregI : Ioo (T - 1 / 8) (T + 1 / 8) ⊆ X.domain.regular :=
    fun r hr => hreg ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hTmem : T ∈ Icc (T - 1 / 8) (T + 1 / 8) := ⟨by linarith, by linarith⟩
  have htds : Real.timeDisplacementSup (T - 1 / 8) (T + 1 / 8) T = 1 / 8 := by
    rw [Real.timeDisplacementSup_eq_max (by linarith),
      show T - 1 / 8 - T = -(1 / 8 : ℝ) by ring, show T + 1 / 8 - T = (1 / 8 : ℝ) by ring,
      abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8), max_self]
  have hRic : ∀ τ ∈ Icc (T - 1 / 8) (T + 1 / 8), ∀ s ∈ Icc (T - 1 / 8) (T + 1 / 8),
      ∀ y : X.data.M,
        riemannianEDistOf (X.data.S.base.metric τ) x y < ENNReal.ofReal lapBoundBallRadius →
          Real.sqrt (normSq0S (X.data.S.base.metric s) y 2 (X.data.S.ricciAt s y)) ≤ 64 := by
    intro τ hτ s hs y hy
    have hball := ball_subset_of_local_ricci_norm X.data.S X.data.isSolution (K := 64)
      (R := 1 / 4) (by norm_num) x hslab hregI hRicT hτ hTmem
    rw [htds] at hball
    exact hRicT s hs y (hball (show riemannianEDistOf (X.data.S.base.metric τ) x y <
      ENNReal.ofReal (Real.exp (-(64 * (1 / 8))) * (1 / 4)) from hy))
  have hR := lapBoundBallRadius_pos
  have hA : (1 / 4 : ℝ) + pstarWindowConstant (Module.finrank ℝ E) lapBoundBallRadius 64 <
      (lapBoundPStarRadius : ℝ) := by
    have h0 := pstarWindowConstant_nonneg 4 hR 64
    rw [hdim]
    unfold lapBoundPStarRadius
    rw [Real.coe_toNNReal _ (by linarith)]
    linarith
  have hmem := mem_kernelParabolicNeighborhood_of_local_ricci X.data.S X.data.isSolution
    X.isKernel ha hb hreg hR (by norm_num : (0 : ℝ) ≤ 64) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (σ := t - T) ⟨by linarith [ht.1], by linarith [ht.2]⟩ hx hRic hA
  have e : T + (t - T) = t := by ring
  rwa [e] at hmem

/-! ## A2d-bound over the child -/

/-- **`CentredPolePastLaplacianBoundStatement` over the interior child.** By
`ClosedUnitRicciSource.mem_pstar_of_curvatureRadius` and `centredPolePStarLinearBound` (with
`Λ₀ = Λ = Λ*`), eventually `|Yⱼ| ≤ C₀ (1 + Λ*)` on `{d_{zᵢ}(pᵢ, x) ≤ 1/4} × [zᵢ - 1/8, zᵢ]`; the
coordinates solve the heat equation on `[zᵢ - δᵢ⁻¹, zᵢ + 1] ⊇ [zᵢ - 1/8, zᵢ]`
(`poleShifted_linearAction_smooth_heat`), so the child gives the bound with
`C = C_lap · C₀ (1 + Λ*)`. -/
theorem centredPolePastLaplacianBound_of_interior
    (hlap : CaloricLaplacianInteriorBoundStatement.{u} E) :
    CentredPolePastLaplacianBoundStatement.{u} E := by
  intro hdim _ A X e y w T₀ L z p B δ D h1 h2 h3 _ _ h6 h7 h8 h9 h10 h11 h12 h13 _ _ j
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  obtain ⟨C₀, hC₀⟩ := centredPolePStarLinearBound (E := E) hdim A X y (fun i => (z i).time) p
    B δ h1 h2 h3 h6 h7 h8 h9 h10 h11 h13
  obtain ⟨Cl, hCl⟩ := hlap
  refine ⟨Cl * (C₀ * (1 + (lapBoundPStarRadius : ℝ))), ?_⟩
  filter_upwards [hC₀ lapBoundPStarRadius] with i hi s hs
  have hinv : (100 : ℝ) ≤ (δ i)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) (h1 i)]
    calc δ i ≤ 1 / 100 := h3 i
      _ = 100⁻¹ := by norm_num
  have hstart : splittingStart (z i).time (δ i) 1 ≤ (z i).time - 100 := by
    unfold splittingStart
    rw [one_pow, mul_one]
    linarith
  have hsm := poleShifted_linearAction_smooth_heat (X i).data.S.base.metric
    (Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1)) (y i) (B i) (z i).time (p i)
    (h9 i) (h10 i)
  have hreg : Icc ((z i).time - 1) ((z i).time + 1) ⊆ (X i).domain.regular :=
    fun t ht => h6 i ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine hCl (X i).data.M (X i).domain (X i).data.S (X i).data.isSolution (z i).time
    (splittingStart (z i).time (δ i) 1) ((z i).time + 1) (C₀ * (1 + (lapBoundPStarRadius : ℝ)))
    (p i) (splittingLinearAction (B i) (poleShiftedCoordinates (y i) (z i).time (p i)) j)
    hreg (h12 i) (by linarith) (by linarith) (hsm.1 j) (hsm.2 j) ?_ s hs
  intro t ht x hx
  have hmem := ClosedUnitRicciSource.mem_pstar_of_curvatureRadius hdim (X i) hreg
    (by linarith [h7 i]) (by linarith [h8 i]) (h12 i) hx
    (t := t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact hi lapBoundPStarRadius le_rfl j (x, t) hmem

end RicciFlow.Bamler.Structure
