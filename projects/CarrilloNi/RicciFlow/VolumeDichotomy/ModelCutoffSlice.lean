/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.PotentialCutoffErrors
import RicciFlow.VolumeDichotomy.CutoffTailBounds
import RicciFlow.VolumeDichotomy.CutoffTailMoment

/-! # A single cutoff level uniform on a compact model time interval -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem modelCenteredCoordinate_affine (hn : normalizedGradientRicciSoliton g f)
    (hdim : Module.finrank ℝ E = 4) {Q : ℝ} (hQ : 0 < Q) (x : M) (s : ℝ) :
    let a := Q / Real.sqrt (Q*f x)
    localSignCenteredPotential hn Q (f x) s =
      fun y => a*scalarCanonicalPotential hn (s/Q) y + a*(2*(s/Q)-f x) := by
  intro a
  funext y
  rw [rescaled_centered_eq_heat hn hdim hQ]
  unfold scalarCanonicalHeat
  ring

theorem modelCenteredCoordinate_gradient (hn : normalizedGradientRicciSoliton g f)
    (hdim : Module.finrank ℝ E = 4) {Q : ℝ} (hQ : 0 < Q) (x y : M) (s : ℝ) :
    let a := Q / Real.sqrt (Q*f x)
    let G := localSignScaledMetric hn Q hQ s
    normGradSqFun G (localSignCenteredPotential hn Q (f x) s) y =
      a^2 * normGradSqFun G (scalarCanonicalPotential hn (s/Q)) y := by
  have he : cutoffCenteredCoordinate hn Q x (fun _ => 1) 1 s =
      localSignCenteredPotential hn Q (f x) s :=
    funext (fun y => by simp [cutoffCenteredCoordinate])
  simpa only [he,mul_one,deriv_const,mul_zero,zero_div,add_zero] using
    cutoffCenteredCoordinate_gradient hn hdim hQ s x y (χ := fun _ => 1) contDiff_const 1

/-- For any probability rows satisfying the centered second-moment bound, a
single level pays for the entire heat residual and the change in Gram entry
uniformly in time. The cutoff profile and interval are fixed before the level. -/
theorem exists_model_cutoff_level (hn : normalizedGradientRicciSoliton g f)
    (hdim : Module.finrank ℝ E = 4) {Q l u : ℝ} (hQ : 0 < Q) (hu : u < Q)
    (x : M) (hx : 0 < f x) (ν : ℝ → Measure M) (hν : ∀ s, IsProbabilityMeasure (ν s))
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {C : ℝ} (hC : 0 ≤ C) (hc : ∀ z, χ z ∈ Icc 0 1)
    (hone : ∀ z ≤ 1, χ z = 1) (hzero : ∀ z ≥ 2, χ z = 0)
    (hd : ∀ z, |deriv χ z| ≤ C ∧ |deriv (deriv χ) z| ≤ C)
    {P : ℝ} (hP : ∀ s ∈ Icc l u,
      let U := localSignCenteredPotential hn Q (f x) s
      Integrable (fun y => (U y) ^ 2) (ν s) ∧ (∫ y, (U y) ^ 2 ∂ν s) ≤ P)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ s ∈ Icc l u,
      let v := cutoffCenteredCoordinate hn Q x χ L
      let G := localSignScaledMetric hn Q hQ s
      let U := localSignCenteredPotential hn Q (f x) s
      (∫⁻ y, ENNReal.ofReal (|deriv (fun r => v r y) s - laplacian (LeviCivita G) G (v s) y| +
        |normGradSqFun G (v s) y - normGradSqFun G U y|) ∂ν s) ≤ ENNReal.ofReal δ := by
  let a := Q / Real.sqrt (Q*f x)
  have ha : 0 < a := div_pos hQ (Real.sqrt_pos.2 (mul_pos hQ hx))
  let b := fun s : ℝ => a*(2*(s/Q)-f x)
  have hbcont : Continuous b := continuous_const.mul ((continuous_const.mul
    (continuous_id.div_const Q)).sub continuous_const)
  obtain ⟨B₀,hB₀⟩ := ((isCompact_Icc (a := l) (b := u)).image hbcont.abs).bddAbove
  let B := max 0 B₀
  have hB : 0 ≤ B := le_max_left _ _
  have hb (s : ℝ) (hs : s ∈ Icc l u) : |b s| ≤ B := (hB₀ ⟨s,hs,rfl⟩).trans (le_max_right _ _)
  obtain ⟨K,hK,hest⟩ := potentialCutoff_tail_bounds χ a B C Q hB hC hQ hc hone hzero hd
  let D := 4*K*(|P|+B^2)/a^2
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  let L := 1+D/δ
  have hL : 1 ≤ L := by dsimp [L]; linarith [div_nonneg hD hδ.le]
  have hL' : 0 < L := zero_lt_one.trans_le hL
  have hfin : (4*K/(L*a^2))*(P+B^2) ≤ δ := by
    have hlt : D ≤ δ*L := by dsimp only [L]; field_simp; nlinarith
    have h0 := (div_le_iff₀ (sq_pos_of_pos ha)).1 hlt
    rw [div_mul_eq_mul_div,div_le_iff₀ (mul_pos hL' (sq_pos_of_pos ha))]
    nlinarith [mul_le_mul_of_nonneg_left (le_abs_self P) (show 0 ≤ 4*K by positivity)]
  refine ⟨L,hL,?_⟩
  intro s hs v G U
  let := hν s
  let F := scalarCanonicalPotential hn (s/Q)
  have hGb (y : M) := scaledPotential_gradient_bounds hn hQ (hs.2.trans_lt hu) y
  have hF (y : M) : 0 ≤ F y := by
    have hbnd := (hGb y).1.trans (hGb y).2
    simpa only [div_mul_cancel₀ _ hQ.ne'] using mul_nonneg hbnd hQ.le
  have hU := modelCenteredCoordinate_affine hn hdim hQ x s
  apply le_trans _ (ENNReal.ofReal_le_ofReal hfin)
  apply affineMoment_cutoff_lintegral (ν s) F U _ ha (hb s hs) hK hL hF
    (congrFun hU) _ (hP s hs).1 (hP s hs).2
  intro y
  have hr := cutoffCenteredCoordinate_heat_residual hn hdim hQ (hs.2.trans_lt hu) x y hχ L
  have hg := cutoffCenteredCoordinate_gradient hn hdim hQ s x y hχ L
  have hg' := modelCenteredCoordinate_gradient hn hdim hQ x y s
  rw [hr,hg,hg',← sub_mul,congrFun hU y]
  exact hest L (F y) (normGradSqFun G F y) (b s) hL (hF y) (hGb y).1 (hGb y).2 (hb s hs)

end RicciFlow.VolumeDichotomy
