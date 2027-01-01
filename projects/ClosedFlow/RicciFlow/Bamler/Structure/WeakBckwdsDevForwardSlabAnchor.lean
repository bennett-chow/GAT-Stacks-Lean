/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevForwardSlabChildren
import RicciFlow.Bamler.Structure.LimitRowAlongCaptureSubconvergeClosed
import RicciFlow.Bamler.Structure.LimitRowAlongCaptureScalarClosed
import RicciFlow.Bamler.Regularity.CurvatureRadiusTime

/-! # Child (3a) of the forward slab, the anchor, over the pole density floor

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`, lines
7293–7296; Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, Section 6 (compactness of points) and
`Thm_smooth_convergence` (Theorem 9.31(c)).

`weakBckwdsDevForwardSlabAnchor_of_densityFloor` proves the frozen
`WeakBckwdsDevForwardSlabAnchorStatement` (`WeakBckwdsDevForwardSlabChildren.lean`) over one
open child, `WeakBckwdsDevAnchorDensityFloorStatement`: a uniform lower bound of the pole kernel
`K(pᵢ, Tᵢ; x'ᵢ, Tᵢ + s₀)`.

* **Radius floor (proved here, `weakBckwdsDevAnchor_radius`).** `|Rm| ≤ 1/100` on
  `B_{Tᵢ}(x'ᵢ, 10) × [Tᵢ - 100, Tᵢ]` makes `10` an admissible curvature radius of the row at
  `(x'ᵢ, Tᵢ)`; the time modulus `curvatureRadius_sq_le_sq_add_time` moves it to
  `r_Rm(x'ᵢ, Tᵢ + s₀) ≥ 1` at `s₀ = -1/(4(n² + 1))`, where `2(n² + 1)|s₀| = 1/2`.
* **Subconvergence (proved, `limitRowAlongCaptureSubconverge`).** Radius floor and density
  floor at the single relative time `s₀` give a further subsequence and a limit point `p` with
  `t(p) = s₀`, on the window `(-1, 0)`.
* **Regular chart (proved, `limitRowAlongCaptureScalar`).** A within-`C` limit of points with a
  radius floor at a window time in `[-1, 0)` is `c(z, t(p))` for a regular chart `c`.

No completeness of chart balls is used (Lane C's 9a-1 is not bound), and no `Thm214Nash`,
`hBoot`, `Box210`, `NoncollapsedRFLimit*` consumer of `hBoot`, all-`φ` or all-`Δ` input.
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

/-! ## The open child -/

variable (E) in
/-- **Child 3a-D: the pole density floor at bounded points** (Bamler II, Section 6 and Theorem
9.31; Bamler III, line 7294). For rows satisfying (i)–(v), points `x'ᵢ` within a bounded
time-`Tᵢ` distance of the basepoints with `|Rm| → 0` on `P(x'ᵢ, Tᵢ; 10) ∩ {s ≥ Tᵢ - 100}`, and
every `s₀ ∈ (-1, 0)`: the pole kernel `K(pᵢ, Tᵢ; x'ᵢ, Tᵢ + s₀)` is eventually `≥ δ` for some
`δ > 0`.

*Why true (route).* By contradiction along a subsequence with `K → 0`. Monotonicity of `d_{W₁}`
under the conjugate heat flow gives `d_{W₁}(ν_{x'ᵢ,Tᵢ; t}, ν_{pᵢ,Tᵢ; t}) ≤ d_{Tᵢ}(x'ᵢ, pᵢ) ≤ R`,
so (Bamler II, Section 6, compactness of conjugate heat flows with bounded `W₁`-distance to the
pole kernel, which needs no density floor) the kernels of `(x'ᵢ, Tᵢ + s₀)` subconverge within an
`𝔽`-limit of the rows to a conjugate heat flow on the limit; the radius floor at `(x'ᵢ, Tᵢ + s₀)`
(`weakBckwdsDevAnchor_radius`, any `s₀ ∈ (-1, 0)`) and `Thm_conv_parab_nbhd` make it the kernel
of a point `x^∞ ∈ ℛ*`, and the convergence is smooth near `x^∞` (Theorem 9.31(c)). The limit
pole density is positive on `ℛ*` (`density_lower` of the glued maps, proved in
`LimitRowGlueFloorsClosed.lean`), so `K(pᵢ, Tᵢ; x'ᵢ, Tᵢ + s₀) → v^∞(x^∞) > 0`, a contradiction.
The step that is not in the library is the `W₁`-form of point compactness: the proved
`limitRowAlongCaptureSubconverge` asks for the density floor itself.

*Refute verdict.* Not vacuous (flat rows with `x'ᵢ` the basepoints: `K ≥ (4π|s₀|)^{-n/2}/2`
eventually). The kernel is read at `Tᵢ + s₀ ∈ (Tᵢ - 1, Tᵢ)`, inside the regular kernel slab
`[Tᵢ - Dᵢ, Tᵢ]` once `Dᵢ ≥ 1`, so no junk value of the supplied kernel is read eventually. `δ`
depends on `s₀` (a Gaussian factor `exp(-R²/|s₀|)` is expected), not on `i`. Without the
curvature hypothesis the claim can fail (`x'ᵢ` drifting into a region where the limit kernel
vanishes is excluded only through regularity of the limit point). -/
def WeakBckwdsDevAnchorDensityFloorStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
    WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ (Rd : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ Rd) →
    (∀ η : ℝ, 0 < η → ∀ᶠ i in atTop, WeakBckwdsDevCurvSmall (X i) (x' i) η) →
  ∀ s₀ ∈ Ioo (-1 : ℝ) 0, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in atTop,
    δ ≤ (X i).kernel (X i).data.basepoint (X i).time (x' i) ((X i).time + s₀)

/-! ## The radius floor -/

/-- **The radius floor at `(x'ᵢ, Tᵢ + s₀)`.** If `|Rm| ≤ 1/100` on
`B_{Tᵢ}(x'ᵢ, 10) × [Tᵢ - 100, Tᵢ]`, then `r_Rm ≥ 1` for the limit row at `Tᵢ + s₀`, for every
`s₀ ∈ (-1, 0]` with `2(n² + 1)|s₀| ≤ 1/2`. -/
theorem weakBckwdsDevAnchor_radius {n : ℕ} {Y : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {D ε : ℕ → ℝ} {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ}
    {U : ℕ → Set (EuclideanSpace ℝ (Fin n))} {ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M}
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ) (hD : ∀ i, 1 < D i) (i : ℕ) {x : (X i).data.M}
    (hc : WeakBckwdsDevCurvSmall (X i) x (1 / 100)) {s₀ : ℝ} (hs₀ : -1 < s₀) (hs₀' : s₀ ≤ 0)
    (hsm : 2 * ((Module.finrank ℝ E : ℝ) ^ 2 + 1) * |s₀| ≤ 1 / 2) :
    ENNReal.ofReal 1 ≤
      curvatureRadius (h.limitRow hD i).S x ((h.limitRow hD i).T + s₀) := by
  set Zr := h.limitRow hD i with hZr
  have hks := h.kernel_start i
  have hDi := hD i
  have hT : Zr.T ∈ Zr.D.carrier :=
    show (X i).time ∈ Icc (X i).kernelStart (X i).time from ⟨by linarith, le_rfl⟩
  have hs : Zr.T + s₀ ∈ Zr.D.carrier :=
    show (X i).time + s₀ ∈ Icc (X i).kernelStart (X i).time from
      ⟨by linarith, by linarith⟩
  have hrad10 : IsCurvatureRadius Zr.S x Zr.T 10 := by
    refine ⟨by norm_num, fun s hsD hst z hz => ?_⟩
    have hsD' : s ∈ Icc (X i).kernelStart (X i).time := hsD
    have hst' := (abs_le.1 hst).1
    have hb := hc s ⟨by norm_num at hst'; linarith, hsD'.2⟩ z
      (ENNReal.toReal_lt_of_lt_ofReal hz)
    exact hb.trans (by norm_num)
  have h10 : ENNReal.ofReal 10 ≤ curvatureRadius Zr.S x Zr.T := hrad10.le_radius
  have htime := curvatureRadius_sq_le_sq_add_time Zr.S Zr.isSolutionOn Zr.interval Zr.regular
    hs hT x
  have he : |Zr.T + s₀ - Zr.T| = |s₀| := by ring_nf
  rw [he] at htime
  by_contra hlt
  have hlt' : curvatureRadius Zr.S x (Zr.T + s₀) ≤ ENNReal.ofReal 1 := (not_le.1 hlt).le
  have hA : ENNReal.ofReal 100 ≤ curvatureRadius Zr.S x Zr.T ^ 2 := by
    calc ENNReal.ofReal 100 = ENNReal.ofReal 10 ^ 2 := by
          rw [← ENNReal.ofReal_pow (by norm_num)]; norm_num
      _ ≤ _ := by gcongr
  have hB : curvatureRadius Zr.S x (Zr.T + s₀) ^ 2 ≤ ENNReal.ofReal 1 := by
    calc curvatureRadius Zr.S x (Zr.T + s₀) ^ 2 ≤ ENNReal.ofReal 1 ^ 2 := by gcongr
      _ = ENNReal.ofReal 1 := by simp
  have hC : ENNReal.ofReal 100 ≤
      ENNReal.ofReal 1 + ENNReal.ofReal (2 * ((Module.finrank ℝ E : ℝ) ^ 2 + 1) * |s₀|) :=
    hA.trans (htime.trans (by gcongr))
  rw [← ENNReal.ofReal_add (by norm_num) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hC
  linarith

/-! ## The closure -/

/-- **`WeakBckwdsDevForwardSlabAnchorStatement` (3a) over the density floor.** At
`s₀ = -1/(4(n² + 1))`: the radius floor (`weakBckwdsDevAnchor_radius`) and the density floor
along the tail `j ↦ j + i₀` feed `limitRowAlongCaptureSubconverge` on the window `(-1, 0)`; the
limit `p` has `t(p) = s₀`, and `limitRowAlongCaptureScalar` gives a regular chart through `p`. -/
theorem weakBckwdsDevForwardSlabAnchor_of_densityFloor
    (hden : WeakBckwdsDevAnchorDensityFloorStatement.{u} E) :
    WeakBckwdsDevForwardSlabAnchorStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ h hD Rd x' hdist hcurv φ R C hlim
  set N : ℝ := (Module.finrank ℝ E : ℝ) ^ 2 with hNdef
  have hN : 0 ≤ N := by positivity
  set s₀ : ℝ := -(1 / (4 * (N + 1))) with hs₀def
  have hq : 0 < 1 / (4 * (N + 1)) := by positivity
  have hq1 : 1 / (4 * (N + 1)) ≤ 1 / 4 := by
    apply one_div_le_one_div_of_le (by norm_num); linarith
  have hs₀ : s₀ ∈ Ioo (-1 : ℝ) 0 := ⟨by linarith, by linarith⟩
  have hsm : 2 * (N + 1) * |s₀| ≤ 1 / 2 := by
    rw [hs₀def, abs_neg, abs_of_pos hq]
    field_simp
    norm_num
  obtain ⟨δ, hδ, hδev⟩ := hden n hdim h2n Y X D ε y U ψ h Rd x' hdist hcurv s₀ hs₀
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.mp ((hcurv (1 / 100) (by norm_num)).and hδev)
  have htol := h.limitRow_tolerance_tendsto hD
  have hφ : StrictMono φ := hlim.1
  obtain ⟨M, hM⟩ := IsLimitRowSlabLimit.exists_setting_restrict htol hlim (-1)
  obtain ⟨hlt, hS⟩ := hM M le_rfl
  have hξ₀ : StrictMono fun j : ℕ => j + i₀ := fun a b hab => Nat.add_lt_add_right hab i₀
  have hge : ∀ j, i₀ ≤ φ (j + i₀) := fun j => le_trans (Nat.le_add_left _ _) (hφ.id_le _)
  have hrad : ∀ j, ENNReal.ofReal 1 ≤ curvatureRadius (h.limitRow hD (φ (j + i₀))).S
      (x' (φ (j + i₀))) ((h.limitRow hD (φ (j + i₀))).T + s₀) := fun j =>
    weakBckwdsDevAnchor_radius h hD _ (hi₀ _ (hge j)).1 hs₀.1 hs₀.2.le hsm
  obtain ⟨ξ, hξ, p, hp, -, hconv⟩ := limitRowAlongCaptureSubconverge Y (h.limitRow hD) htol φ R C
    hlim (-1) M hlt hS s₀ s₀ hs₀.1 hs₀.1.le hs₀.2 1 one_pos δ hδ (fun j => j + i₀) hξ₀
    (fun _ => s₀) (fun j => x' (φ (j + i₀))) (fun _ => ⟨le_rfl, le_rfl⟩) hrad
    (fun j => (hi₀ _ (hge j)).2)
  have hpt : (p.time : ℝ) = s₀ := le_antisymm hp.2 hp.1
  obtain ⟨-, -, c, hs, z, hcz, -⟩ := limitRowAlongCaptureScalar E Y (h.limitRow hD) htol φ R C
    hlim (-1) M hlt hS 1 one_pos (fun j => ξ j + i₀) (hξ₀.comp hξ) (fun _ => s₀)
    (fun j => x' (φ (ξ j + i₀))) (fun j => hrad (ξ j)) p (by rw [hpt]; exact hs₀.1)
    (by rw [hpt]; exact hs₀.1.le) (by rw [hpt]; exact hs₀.2) hconv
  have hs' : s₀ ∈ c.times := hpt ▸ hs
  refine ⟨fun j => ξ j + i₀, hξ₀.comp hξ, c, z, s₀, hs', hs₀, ?_⟩
  have hpe : c.toSpaceTime (z, ⟨s₀, hs'⟩) = p := by
    rw [← hcz]
    congr 2
    exact Subtype.ext hpt.symm
  rw [hpe]
  exact hconv

end RicciFlow.Bamler.Structure
