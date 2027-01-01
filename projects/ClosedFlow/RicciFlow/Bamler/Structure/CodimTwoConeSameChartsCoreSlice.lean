/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitChartScalar
import RicciFlow.Bamler.Structure.CodimTwoConeSameChartsCoordProof

/-! **OFF-ROUTE for Prop 16.1 (Lane C, 2026-11-30).** The same-chart transfers (Coord, Radial,
Metric, Exhaustion), their fills and `CodimTwoRegularChartStaticExtendUniformStatementGen` are
not on the Prop 16.1 route: `hConeLimG` is proved at a single age
(`codimTwoConeSliceLimitGen`, `Prop161Proved.lean`, via `codimTwoConeSliceLimitGen_of_singleAge`),
which needs no every-age family and no age propagation. Kept for reference; not deleted. -/

/-! # Time slices of joint convergence to a static limit

The analytic half of the age drift (Bamler III, proof of `Prop_eps_reg_codim_2`, lines
5915–5935): if space-time reads `F k (t, z)` converge jointly in `C^p` on a set `S` to a limit
`F₀` that is static (`F₀ (t₁, ·) = F₀ (t₂, ·)`), then the time-slices at `t₁` and `t₂` differ
by `o(1)` in `C^p` on every `K` with `{t₁, t₂} × K ⊆ S ∩ O`.

* `mapCPConvergenceOn_time_slice`: joint `C^p` convergence restricts to the slice `{t} × K`
  (from `mapCPConvergenceOn_affine_slice`);
* `mapCPConvergenceOn_slice_drift_of_static`: the drift between two slices of a static limit.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open DifferentialGeometry.CheegerGromovCompactness
open scoped ContDiff Topology
namespace RicciFlow.Bamler.Structure

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The inclusion `z ↦ (0, z)` has norm at most one. -/
theorem norm_inr_le_one : ‖ContinuousLinearMap.inr ℝ ℝ V‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp

/-- **Joint convergence restricts to a time slice.** -/
theorem mapCPConvergenceOn_time_slice {S O : Set (ℝ × V)} (hO : IsOpen O) {K : Set V} {p : ℕ}
    {F : ℕ → ℝ × V → ℝ} {F₀ : ℝ × V → ℝ} (hF : ∀ k, ContDiffOn ℝ p (F k) O)
    (hF₀ : ContDiffOn ℝ p F₀ O) {t : ℝ} (hK : ∀ z ∈ K, ((t, z) : ℝ × V) ∈ S ∩ O)
    (h : MapCPConvergenceOn S p F F₀) :
    MapCPConvergenceOn K p (fun k z => F k (t, z)) (fun z => F₀ (t, z)) := by
  have he : ∀ z : V, ContinuousLinearMap.inr ℝ ℝ V z + ((t, 0) : ℝ × V) = (t, z) := fun z => by
    simp
  have h' := ChartScalar.mapCPConvergenceOn_affine_slice hO hF hF₀
    (ContinuousLinearMap.inr ℝ ℝ V) norm_inr_le_one ((t, 0) : ℝ × V)
    (fun z hz => by rw [he]; exact hK z hz) h
  simpa only [he] using h'

/-- A slice `z ↦ G (t, z)` of a map `C^p` on an open set is `C^p` at `z` when `(t, z)` lies in
the open set. -/
theorem contDiffAt_time_slice {O : Set (ℝ × V)} (hO : IsOpen O) {p : ℕ} {G : ℝ × V → ℝ}
    (hG : ContDiffOn ℝ p G O) {t : ℝ} {z : V} (hz : ((t, z) : ℝ × V) ∈ O) :
    ContDiffAt ℝ p (fun w => G (t, w)) z :=
  (hG.contDiffAt (hO.mem_nhds hz)).comp z (contDiffAt_const.prodMk contDiffAt_id)

/-- **The drift between two slices of a static limit.** If `F k → F₀` in `C^p` on `S`, all
`C^p` on an open `O`, and `F₀ (t₁, ·) = F₀ (t₂, ·)`, then `F k (t₂, ·) - F k (t₁, ·) → 0` in
`C^p` on every `K` with `{t₁, t₂} × K ⊆ S ∩ O`. -/
theorem mapCPConvergenceOn_slice_drift_of_static {S O : Set (ℝ × V)} (hO : IsOpen O)
    {K : Set V} {p : ℕ} {F : ℕ → ℝ × V → ℝ} {F₀ : ℝ × V → ℝ}
    (hF : ∀ k, ContDiffOn ℝ p (F k) O) (hF₀ : ContDiffOn ℝ p F₀ O) {t₁ t₂ : ℝ}
    (hK₁ : ∀ z ∈ K, ((t₁, z) : ℝ × V) ∈ S ∩ O) (hK₂ : ∀ z ∈ K, ((t₂, z) : ℝ × V) ∈ S ∩ O)
    (hstat : ∀ z, F₀ (t₁, z) = F₀ (t₂, z)) (h : MapCPConvergenceOn S p F F₀) :
    MapCPConvergenceOn K p (fun k z => F k (t₂, z) - F k (t₁, z)) (fun _ => 0) := by
  have h₂ := mapCPConvergenceOn_time_slice hO hF hF₀ hK₂ h
  have h₁ := mapCPConvergenceOn_time_slice hO hF hF₀ hK₁ h
  have hd := sameCharts_mapCPConvergenceOn_sub h₂ h₁
    (fun z hz => contDiffAt_time_slice hO hF₀ (hK₂ z hz).2)
    (fun z hz => contDiffAt_time_slice hO hF₀ (hK₁ z hz).2)
    (Eventually.of_forall fun k z hz =>
      ⟨contDiffAt_time_slice hO (hF k) (hK₂ z hz).2,
        contDiffAt_time_slice hO (hF k) (hK₁ z hz).2⟩)
  have h0 : (fun z => F₀ (t₂, z) - F₀ (t₁, z)) = fun _ => (0 : ℝ) :=
    funext fun z => by rw [hstat z, sub_self]
  rwa [h0] at hd

end RicciFlow.Bamler.Structure
