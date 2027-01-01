/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscFrameEnergy

/-! # The native logarithm in a divisor chart -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open DifferentialGeometry.DifferentialForm
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
local notation "Sc" => C^∞⟮II, M; ℝ⟯

/-- Regular part of one divisor chart. Only the reference
and the endpoint sum extend over the enlarged ball. The
positive smooth factor is that of the actual product. -/
def nativeDiscAdaptedPatch (L : Sc) (h : SmoothRiemannianMetric II M)
    (Θ : Form E M 2) (n : ℕ) (V : Set M) : Prop :=
  ∃ r : ℝ, (0 < r) ∧
    let Ω : TopologicalSpace.Opens (Model (n + 2)) := ⟨Metric.ball 0 (2 * r), Metric.isOpen_ball⟩
    ∃ (g : LocalMetric (n + 1) Ω) (F : Semipositive.Field (n + 1))
      (s : Finset (Fin (n + 2))) (q : Model (n + 2) → ℝ) (ψ : Model (n + 2) → M),
      Kahler.Hermitian g ∧ SemipositiveGeometry Ω F ∧ ContDiffOn ℝ ∞ q Ω ∧
      (∀ x ∈ (Ω : Set (Model (n + 2))), 0 < q x) ∧
      (∀ i ∈ s, ∀ x ∈ Metric.ball (0 : Model (n + 2)) (2 * r), coordinate n x = 0 →
        (RankMass.complexGram (tangentBilinear (swappedField F i x))).rank ≤ n) ∧
      (∀ x ∈ (Ω : Set (Model (n + 2))), (∀ i ∈ s, coord n i x ≠ 0) →
        let e := mfderiv 𝓘(ℝ, Model (n + 2)) II ψ x
        MDifferentiableAt 𝓘(ℂ, Model (n + 2)) 𝓘(ℂ, E) ψ x ∧
        (∀ v w, g.inner x v w = h.inner (ψ x) (e v) (e w)) ∧
        (∀ v w, F x v w = Θ (ψ x) ![e v, J (ψ x) (e w)]) ∧
        L (ψ x) = 1 - Real.log (q x * ∏ i ∈ s, ‖coord n i x‖ ^ 2)) ∧
      ∀ p ∈ V, ∃ x ∈ Metric.closedBall (0 : Model (n + 2)) r,
        (∀ i ∈ s, coord n i x ≠ 0) ∧ ψ x = p

/-- Uniform reference comparison from the actual local
product and pullbacks in an adapted chart. -/
def nativeDiscAdaptedPatchContract (L : Sc) : Prop :=
  ∀ (h : SmoothRiemannianMetric II M) (Θ : Form E M 2) (n : ℕ) (V : Set M),
    CanonicalKahlerPotential.IsKahler h → IsClosedReal11 Θ → nativeDiscAdaptedPatch L h Θ n V →
    let Q := differentialWedge L (manifoldDc J L L.contMDiff)
    let R : Form E M ((n + 2) * 2) := castForm (by omega) (wedge (formWedgePow Θ (n + 1)) Q)
    let P : Form E M ((n + 2) * 2) := castForm (by omega)
      (formWedgePow (canonicalFundamentalForm h) (n + 2))
    ∃ K : ℝ, And (0 < K) (∀ b : Module.Basis (Fin ((n + 2) * 2)) ℝ E, IsComplexOriented b →
      ∀ p ∈ V, R p (fun i => (b i : TangentSpace II p)) ≤
        K * P p (fun i => (b i : TangentSpace II p)))

open private canonicalJ_in_preferred_coordinates
  from RicciFlow.Analysis.Complex.CanonicalRealTangentJMap
open private fieldForm_apply_raw from RicciFlow.Analysis.Complex.DivisorNormalWeight
open private hermitian_reference from RicciFlow.Geometry.Flow.RicciFlow.NativePhysicalTraceMass

private lemma product_log {n : ℕ} (s : Finset (Fin (n + 2))) (x : Model (n + 2))
    (hx : ∀ i ∈ s, coord n i x ≠ 0) (q : ℝ) (hq : 0 < q) :
    1 - Real.log (q * ∏ i ∈ s, ‖coord n i x‖ ^ 2) = 1 - Real.log q + totalLog n s x := by
  have hn (i) (hi : i ∈ s) : ‖coord n i x‖ ^ 2 ≠ 0 :=
    pow_ne_zero _ (norm_ne_zero_iff.mpr (hx i hi))
  rw [Real.log_mul hq.ne' (Finset.prod_ne_zero_iff.mpr hn), Real.log_prod hn]
  simp only [totalLog, logLimit, weightedNorm, neg_zero, Real.exp_zero, one_mul,
    Complex.normSq_eq_norm_sq, Finset.sum_neg_distrib]
  ring

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
private lemma diff_patch {d : ℕ} (L : Sc) (ψ : Model d → M) (f : Model d → ℝ)
    (x : Model d) (hψ : MDifferentiableAt 𝓘(ℂ, Model d) 𝓘(ℂ, E) ψ x)
    (hf : (⇑L) ∘ ψ =ᶠ[𝓝 x] f) (v : Model d) :
    mvfderiv II L (ψ x) (mfderiv 𝓘(ℝ, Model d) II ψ x v) = fderiv ℝ f x v := by
  have hr := ComplexManifold.mdifferentiableAt_real_of_complex hψ
  have he := mvfderiv_comp_apply x (L.contMDiff.mdifferentiable (by simp) (ψ x)) hr v
  rw [mvfderiv_eq_fderiv, hf.fderiv_eq] at he
  exact he.symm

omit [FiniteDimensional ℂ E] in
private lemma patch_J {d : ℕ} (ψ : Model d → M) (x : Model d)
    (hψ : MDifferentiableAt 𝓘(ℂ, Model d) 𝓘(ℂ, E) ψ x) (v : Model d) :
    let e := mfderiv 𝓘(ℝ, Model d) II ψ x
    e (complexJ d v) = J (ψ x) (e v) := by
  have he := canonicalRealTangentJ_mfderiv hψ v
  erw [canonicalJ_in_preferred_coordinates (E := Model d) x v] at he
  exact he

omit [FiniteDimensional ℂ E] in
private lemma frame_reference {n : ℕ} (Ω : TopologicalSpace.Opens (Model (n + 1)))
    (g : LocalMetric n Ω) (hg : Kahler.Hermitian g)
    (h : SmoothRiemannianMetric II M) (hh : CanonicalKahlerPotential.IsKahler h)
    (x : Model (n + 1)) (hx : x ∈ (Ω : Set (Model (n + 1))))
    (p : M) (e : Model (n + 1) →L[ℝ] TangentSpace II p)
    (he : ∀ v, e (complexJ (n + 1) v) = J p (e v))
    (hB : ∀ v w, g.inner x v w = h.inner p (e v) (e w)) :
    (canonicalFundamentalForm h p).compContinuousLinearMap e = Kahler.fundamentalForm g x := by
  ext v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  have he' : e ∘ ![v 0, v 1] = ![e (v 0), e (v 1)] := by
    ext i
    fin_cases i <;> rfl
  erw [hv, compContinuousLinearMap_apply, he', canonicalFundamentalForm_apply h hh.1,
    Kahler.fundamentalForm_apply hg hx, hB, he]

omit [FiniteDimensional ℂ E] in
private lemma frame_endpoint {n : ℕ} (F : Semipositive.Field n) (x : Model (n + 1))
    (Θ : Form E M 2) (ht : IsClosedReal11 Θ) (p : M)
    (e : Model (n + 1) →L[ℝ] TangentSpace II p)
    (he : ∀ v, e (complexJ (n + 1) v) = J p (e v))
    (hF : ∀ v w, F x v w = Θ p ![e v, J p (e w)]) :
    (Θ p).compContinuousLinearMap e = fieldForm F x := by
  ext v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  have he' : e ∘ ![v 0, v 1] = ![e (v 0), e (v 1)] := by
    ext i
    fin_cases i <;> rfl
  have hswap : Θ p ![e (v 1), e (v 0)] = -Θ p ![e (v 0), e (v 1)] := by
    simpa using (Θ p).toAlternatingMap.map_swap (v := ![e (v 0), e (v 1)])
      (i := (0 : Fin 2)) (j := 1) (by decide)
  have hf : fieldForm F x = fieldForm (fun _ => F x) (0 : Model (n + 1)) := rfl
  rw [hv, compContinuousLinearMap_apply, he', hf, fieldForm_apply_raw, hF, hF, he, he,
    ht.2, ht.2, hswap]
  ring

-- The earlier applications are check modules. Replay just the two chart
-- calculations privately to keep the production import graph independent.
namespace AdaptedChart

private def patchCrossingEnergy : Prop :=
  ∀ (n : ℕ) (B : Semipositive.Field (n + 1)) (R : ℝ), 0 < R →
    SemipositiveGeometry ⟨Metric.ball 0 (2 * R), Metric.isOpen_ball⟩ B →
    ∀ (s : Finset (Fin (n + 2))) (u : Model (n + 2) → ℝ),
      ContDiffOn ℝ ∞ u (Metric.ball 0 (2 * R)) →
      (∀ i ∈ s, ∀ x ∈ Metric.ball (0 : Model (n + 2)) (2 * R), coordinate n x = 0 →
        (RankMass.complexGram (tangentBilinear (swappedField B i x))).rank ≤ n) →
      ∃ C : ℝ, And (0 < C) (∀ x ∈ Metric.closedBall (0 : Model (n + 2)) R,
        (∀ i ∈ s, coord n i x ≠ 0) →
          weightedEnergy (fieldWeight B) (fun y => u y + totalLog n s y) x ≤ C)

open private swapReal fieldWeight_swap weightedPair_swap semipositiveGeometry_swap
  weightedPair_finset_bound weightedPair_abs_bound contDiffOn_fderiv_local
  from RicciFlow.Analysis.Complex.CoordinateNormalCrossingCapacity
open private contDiffOn_weightedTrace contDiffOn_wedge
  from RicciFlow.Analysis.Complex.CoordinateLogMass

private lemma local_energy_bound {n : ℕ} (B : Semipositive.Field (n + 1))
    (R : ℝ) (hR : 0 < R) (hB : SemipositiveGeometry ⟨Metric.ball 0 (2 * R), Metric.isOpen_ball⟩ B)
    (u : Model (n + 2) → ℝ) (hu : ContDiffOn ℝ ∞ u (Metric.ball 0 (2 * R))) :
    ∃ C : ℝ, ∀ x ∈ Metric.closedBall (0 : Model (n + 2)) R,
      weightedEnergy (fieldWeight B) u x ≤ C := by
  let Ω : TopologicalSpace.Opens (Model (n + 2)) := ⟨Metric.ball 0 (2 * R), Metric.isOpen_ball⟩
  have hd := contDiffOn_fderiv_local (U := Ω) hu
  have ht : ContDiffOn ℝ ∞ (weightedEnergy (fieldWeight B) u) Ω := by
    apply contDiffOn_const.mul
    apply contDiffOn_weightedTrace (contDiffOn_fieldWeight hB.1)
    apply contDiffOn_wedge
    · exact (ofSubsingletonLIE (𝕜 := ℝ) (E := Model (n + 2)) (F := ℝ)
        (0 : Fin 1)).toContinuousLinearMap.contDiff.comp_contDiffOn hd
    · exact (dCMap (n + 2)).contDiff.comp_contDiffOn hd
  have hi : Metric.closedBall (0 : Model (n + 2)) R ⊆ (Ω : Set (Model (n + 2))) :=
    fun _ hx => Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt (by linarith))
  obtain ⟨C, hc⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn
    (ht.continuousOn.mono hi)
  exact ⟨C, fun x hx => (le_abs_self _).trans (hc x hx)⟩

private lemma coord_diff {n : ℕ} (i : Fin (n + 2)) (x : Model (n + 2))
    (hx : coord n i x ≠ 0) :
    DifferentiableAt ℝ (logLimit (coord n i) (fun _ => 0)) x := by
  have hd := ((((coord n i).restrictScalars ℝ).hasFDerivAt (x := x)).norm_sq.log
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))).neg.differentiableAt
  have he : logLimit (coord n i) (fun _ => 0) =
      fun y => -Real.log (‖coord n i y‖ ^ 2) := by
    funext y
    simp only [logLimit, weightedNorm, neg_zero, Real.exp_zero, one_mul, Complex.normSq_eq_norm_sq]
  rw [he]
  exact hd

private lemma coord_estimate {n : ℕ} {B : Semipositive.Field (n + 1)}
    {R : ℝ} (hR : 0 < R)
    (hB : SemipositiveGeometry ⟨Metric.ball 0 (2 * R), Metric.isOpen_ball⟩ B)
    (i : Fin (n + 2))
    (hr : ∀ x ∈ Metric.ball (0 : Model (n + 2)) (2 * R), coordinate n x = 0 →
      (RankMass.complexGram (tangentBilinear (swappedField B i x))).rank ≤ n) :
    ∃ C : ℝ, ∀ x ∈ Metric.closedBall (0 : Model (n + 2)) R, coord n i x ≠ 0 →
      weightedEnergy (fieldWeight B) (logLimit (coord n i) (fun _ => 0)) x ≤ C := by
  obtain ⟨C, _, hc⟩ := (native_disc_normal_energy n (swappedField B i)).2 R hR
    (semipositiveGeometry_swap hB i) hr
  refine ⟨C, ?_⟩
  intro x hx hi
  let y := swapCoord n i x
  have hy : swapCoord n i y = x := swapCoord_involutive i x
  have hxy : coordinate n y ≠ 0 := by rw [← coord_swapCoord i y, hy]; exact hi
  have hcy : y ∈ Metric.closedBall (0 : Model (n + 2)) R := by
    simpa only [y, Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map] using hx
  let f := logLimit (coord n i) (fun _ => 0)
  have he : rawLog n = f ∘ swapCoord n i := by
    funext z
    simp only [f, Function.comp_apply, rawLog, logLimit, weightedNorm, neg_zero, Real.exp_zero,
      one_mul, Complex.normSq_eq_norm_sq, coord_swapCoord]
  have hd : fderiv ℝ (rawLog n) y = (fderiv ℝ f x).comp (swapReal n i) := by
    rw [he]
    have hf : DifferentiableAt ℝ f (swapCoord n i y) := by
      rw [hy]
      exact coord_diff i x hi
    have e := (hf.hasFDerivAt.comp y (swapReal n i).hasFDerivAt).fderiv
    rw [hy] at e
    exact e
  have h := hc y hcy hxy
  rw [weightedEnergy, hd, fieldWeight_swap, weightedPair_swap, hy] at h
  exact h

private lemma sum_estimate {n : ℕ} {T : RealForm (n + 1) (2 * n)}
    (hT : PositiveWeight T) (p q : Model (n + 1) →L[ℝ] ℝ) :
    weightedPair T (p + q) (p + q) ≤ 2 * (weightedPair T p p + weightedPair T q q) := by
  have h := (le_abs_self _).trans (weightedPair_abs_bound hT p q)
  have h' := (le_abs_self _).trans (weightedPair_abs_bound hT q p)
  simp only [weightedPair_add_left, weightedPair_add_right]
  linarith only [h, h']

/-- Each branch is bounded using its own transverse coordinate.
The cross terms cost only the cardinality of the finite set. -/
private theorem native_disc_crossing_energy : patchCrossingEnergy := by
  intro n B R hR hB s u hu hr
  obtain ⟨D, hd⟩ := local_energy_bound B R hR hB u hu
  choose! C hc using fun i (hi : i ∈ s) => coord_estimate hR hB i (hr i hi)
  let M := 2 * (D + (s.card : ℝ) * ∑ i ∈ s, C i)
  refine ⟨max 1 M, lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
  intro x hx hx'
  have hxo : x ∈ Metric.ball (0 : Model (n + 2)) (2 * R) :=
    Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt (by linarith))
  have hT := positiveWeight_field (B := B)
    (hB.2.1 x hxo) (hB.2.2.1 x hxo) (hB.2.2.2 x hxo)
  let a := fun i => logLimit (coord n i) (fun _ => 0)
  have ha (i) (hi : i ∈ s) : DifferentiableAt ℝ (a i) x := coord_diff i x (hx' i hi)
  have hu' := (hu.contDiffAt (Metric.isOpen_ball.mem_nhds hxo)).differentiableAt (by simp)
  have he : fderiv ℝ (fun y => u y + totalLog n s y) x =
      fderiv ℝ u x + ∑ i ∈ s, fderiv ℝ (a i) x := by
    exact (hu'.hasFDerivAt.add (HasFDerivAt.fun_sum fun i hi => (ha i hi).hasFDerivAt)).fderiv
  unfold weightedEnergy
  rw [he]
  apply le_trans _ (le_max_right 1 M)
  apply (sum_estimate hT _ _).trans
  refine mul_le_mul_of_nonneg_left (add_le_add (hd x hx) ?_) (by norm_num)
  apply (weightedPair_finset_bound hT s (fun i => fderiv ℝ (a i) x)).trans
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => hc i hi x hx (hx' i hi))
    (by positivity)

private def patchChartEnergy (L : Sc) : Prop :=
  ∀ B Θ : Form E M 2, IsClosedReal11 B → (∀ p v, v ≠ 0 → 0 < B p ![v, J p v]) →
  ∀ (n : ℕ) (F : Semipositive.Field (n + 1)) (r : ℝ), 0 < r →
    let Ω : TopologicalSpace.Opens (Model (n + 2)) := ⟨Metric.ball 0 (2 * r), Metric.isOpen_ball⟩
    SemipositiveGeometry Ω F → ∀ g : LocalMetric (n + 1) Ω, Kahler.Hermitian g →
    ∀ (s : Finset (Fin (n + 2))) (u : Model (n + 2) → ℝ), ContDiffOn ℝ ∞ u Ω →
      (∀ i ∈ s, ∀ x ∈ Metric.ball (0 : Model (n + 2)) (2 * r), coordinate n x = 0 →
        (RankMass.complexGram (tangentBilinear (swappedField F i x))).rank ≤ n) →
      ∃ K : ℝ, And (0 < K) (∀ x ∈ Metric.closedBall (0 : Model (n + 2)) r,
        (∀ i ∈ s, coord n i x ≠ 0) →
        ∀ (p : M) (e : Model (n + 2) →L[ℝ] TangentSpace II p),
          (∀ v, e (complexJ (n + 2) v) = J p (e v)) →
          (B p).compContinuousLinearMap e = Kahler.fundamentalForm g x →
          (Θ p).compContinuousLinearMap e = fieldForm F x →
          (∀ v, mvfderiv II L p (e v) = fderiv ℝ (fun y => u y + totalLog n s y) x v) →
          let Q := differentialWedge L (manifoldDc J L L.contMDiff)
          let R : Form E M ((n + 2) * 2) := castForm (by omega)
            (wedge (formWedgePow Θ (n + 1)) Q)
          let P : Form E M ((n + 2) * 2) := castForm (by omega) (formWedgePow B (n + 2))
          ∀ b : Module.Basis (Fin ((n + 2) * 2)) ℝ E, IsComplexOriented b →
            let v := fun i => (b i : TangentSpace II p)
            R p v ≤ K * P p v)

private lemma divide_density {d d₀ P R A U : ℝ} (hd : 0 < d₀) (hle : d₀ ≤ d)
    (hp : 0 ≤ P) (ha : 0 < A) (hu : U ≤ A) (he : d * R = U * P) : R ≤ A / d₀ * P := by
  rw [div_mul_eq_mul_div₀]
  apply le_div_iff₀ hd |>.mpr
  by_cases hr : 0 ≤ R
  · rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hle hr).trans
      (he.le.trans (mul_le_mul_of_nonneg_right hu hp))
  exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hr) hd.le).trans (mul_nonneg ha.le hp)

/-- Minimize only the reference density, including over
the hyperplanes. No inverse of the endpoint field occurs. -/
private theorem native_disc_chart_energy (L : Sc) : patchChartEnergy L := by
  intro B Θ hc hp n F r hr Ω hF g hg s u hu hRank
  obtain ⟨A, ha, hA⟩ := native_disc_crossing_energy n F r hr hF s u hu hRank
  let K := Metric.closedBall (0 : Model (n + 2)) r
  have hi : K ⊆ (Ω : Set (Model (n + 2))) :=
    fun _ hx => Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt (by linarith))
  have hK : IsCompact K := isCompact_closedBall _ _
  have hne : K.Nonempty := ⟨0, Metric.mem_closedBall_self hr.le⟩
  obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn hne ((Kahler.continuousOn_density hg).mono hi)
  let c := 2 * ((n + 2).factorial : ℝ)
  have hc' : 0 < c := by dsimp only [c]; positivity
  have hd : 0 < c * Kahler.density g y := mul_pos hc' (Kahler.density_pos g (hi hy))
  refine ⟨A / (c * Kahler.density g y), div_pos ha hd, ?_⟩
  intro x hx hcoord p e he hB hΘ hf Q R P b hb v
  obtain ⟨hpos, heq⟩ := native_disc_frame_energy L B Θ hc hp (n + 1) Ω g hg F
    (fun z => u z + totalLog n s z) x (hi hx) p e he hB hΘ hf b hb
  exact divide_density hd (mul_le_mul_of_nonneg_left (hmin hx) hc'.le)
    hpos ha (hA x hx hcoord) heq

end AdaptedChart

/-- Pass from the smooth factor and divisor product to the energy
inequality on the regular part of the closed subball. -/
theorem native_disc_adapted_patch (L : Sc) : nativeDiscAdaptedPatchContract L := by
  intro h Θ n V hh ht data Q R P
  obtain ⟨r, hr, rest⟩ := data
  let Ω : TopologicalSpace.Opens (Model (n + 2)) := ⟨Metric.ball 0 (2 * r), Metric.isOpen_ball⟩
  obtain ⟨g, F, s, q, ψ, hg, hF, hq, hp, hRank, hchart, hcov⟩ := rest
  let u := fun x => 1 - Real.log (q x)
  have hu : ContDiffOn ℝ ∞ u Ω := contDiffOn_const.sub (hq.log (fun x hx => (hp x hx).ne'))
  have hc : IsClosedReal11 (canonicalFundamentalForm h) :=
    ⟨hh.2, (hermitian_reference h hh.1).1⟩
  have hb' (p v) (hv : v ≠ 0) : 0 < canonicalFundamentalForm h p ![v, J p v] := by
    rw [canonicalFundamentalForm_apply h hh.1, hh.1]
    exact h.pos p v hv
  obtain ⟨K, hK, hbound⟩ := AdaptedChart.native_disc_chart_energy L _ Θ hc hb'
    n F r hr hF g hg s u hu hRank
  refine ⟨K, hK, ?_⟩
  intro b hb p hv
  obtain ⟨x, hx, hxs, rfl⟩ := hcov p hv
  have hxo : x ∈ (Ω : Set (Model (n + 2))) :=
    Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt (by linarith))
  obtain ⟨hψ, hB, hΘ, _⟩ := hchart x hxo hxs
  have he := patch_J ψ x hψ
  let e : Model (n + 2) →L[ℝ] TangentSpace II (ψ x) := mfderiv 𝓘(ℝ, Model (n + 2)) II ψ x
  have hf : (⇑L) ∘ ψ =ᶠ[𝓝 x] fun y => u y + totalLog n s y := by
    have hxreg := (mem_regularSet_iff Ω s x).mpr ⟨hxo, hxs⟩
    filter_upwards [(regularSet n Ω s).isOpen.mem_nhds hxreg] with y hy
    obtain ⟨hyΩ, hys⟩ := (mem_regularSet_iff Ω s y).mp hy
    exact (hchart y hyΩ hys).2.2.2.trans (product_log s y hys _ (hp y hyΩ))
  exact hbound x hx hxs (ψ x) e he (frame_reference Ω g hg h hh x hxo (ψ x) e he hB)
    (frame_endpoint F x Θ ht (ψ x) e he hΘ) (diff_patch L ψ _ x hψ hf) b hb

end DifferentialGeometry.PDE.RicciFlow
end
