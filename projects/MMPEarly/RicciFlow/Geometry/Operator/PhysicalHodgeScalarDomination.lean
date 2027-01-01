/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.ScalarCovectorFormComparison
import RicciFlow.Geometry.Operator.PhysicalMinimalHodgeRealization
import RicciFlow.Analysis.Complex.SNCCanonicalScalarHeat
import RicciFlow.Analysis.Sobolev.ScalarVariationalResolvent
import RicciFlow.Analysis.Sobolev.ScalarH1Lattice
import Mathlib.Topology.UniformSpace.Dini
import RicciFlow.Analysis.Sobolev.CanonicalComplexScalarHeat

/-! # Actual fixed-metric physical Hodge/scalar domination

The approved fixed-geometry native contract. The proof below constructs its physical comparison.
The Hodge generator is nonnegative, its heat has generator -A, and the scalar resolvent
is (r + A_s)⁻¹. The Ricci lower bound therefore produces exp(κt), not moving-Ricci cancellation.
-/
noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal.Realization
  (PositiveShift FormResolvents resolvent shiftedPair OperatorContract ResolventContract
    HeatContract PhysicalCalculus)
open DifferentialGeometry.Geometry.Riemannian.Forms.ScalarComparison
  (baseCore HodgeDomain ScalarDomain ScalarL2 CoreWeitzenbock PhysicalNorm FormNorm
    IdealTests Aligned RicciLower)
open DifferentialGeometry.ComplexDifferential.SNCCanonicalScalarHeat (heat)

namespace DifferentialGeometry.Geometry.Riemannian.Forms.PhysicalScalarDomination
universe uE uH uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Positive physical shift on the Hodge side. -/
def raisedShift (r : PositiveShift) (κ : ℝ) (hκ : 0 ≤ κ) : PositiveShift :=
  ⟨(r : ℝ) + κ, add_pos_of_pos_of_nonneg r.property hκ⟩

/-- The same n+1 backward Euler subdivision on both original carriers. -/
def timeRate (t : PositiveShift) (n : ℕ) : PositiveShift :=
  ⟨((n : ℝ) + 1) / (t : ℝ), by
    change (0 : ℝ) < ((n : ℝ) + 1) / (t : ℝ)
    exact div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one) t.property⟩

/-- r(r+κ+A_H)⁻¹, with the exact original physical realization. -/
def hodgeStep (g : SmoothRiemannianMetric I M) (W : FormResolvents (baseCore g))
    (κ : ℝ) (hκ : 0 ≤ κ) (r : PositiveShift) : CovectorL2 g →L[ℝ] CovectorL2 g :=
  (r : ℝ) • resolvent (baseCore g) W (raisedShift r κ hκ)

/-- r(r+A_s)⁻¹, the existing native scalar variational operator. -/
def scalarStep (g : SmoothRiemannianMetric I M) (r : PositiveShift) :
    ScalarL2 g →L[ℝ] ScalarL2 g :=
  (r : ℝ) • scalarResolvent g r r.property

/-- The literal positive-part test is constructed in the existing scalar minimal domain. -/
def positiveTest (g : SmoothRiemannianMetric I M)
    (N : CovectorL2 g → ScalarL2 g) (ν : HodgeDomain g → ScalarDomain g)
    (W : FormResolvents (baseCore g)) (κ : ℝ) (hκ : 0 ≤ κ)
    (r : PositiveShift) (f : CovectorL2 g) : ScalarDomain g :=
  scalarH1PosPart g (ν (W (raisedShift r κ hκ) f) -
    scalarVariationalSolution g r r.property (N f))

/-- The mixed test, its two actual variational equations and its vanishing are outputs. -/
def MixedResolventTest (g : SmoothRiemannianMetric I M)
    (N : CovectorL2 g → ScalarL2 g) (ν : HodgeDomain g → ScalarDomain g)
    (W : FormResolvents (baseCore g)) (κ : ℝ) (hκ : 0 ≤ κ) : Prop :=
  let B := baseCore g
  let μ := riemannianVolumeMeasure I M g
  ∀ (r : PositiveShift) (f : CovectorL2 g),
    let u := W (raisedShift r κ hκ) f
    let v := scalarVariationalSolution g r r.property (N f)
    let b := positiveTest g N ν W κ hκ r f
    (∀ᵐ x ∂μ, 0 ≤ scalarH1ToL2 g b x ∧ scalarH1ToL2 g b x ≤ N (realize B u) x) ∧
    ∃ w : HodgeDomain g,
      Aligned g N (realize B u) (realize B w) (scalarH1ToL2 g b) ∧
      scalarMinimalEnergy g (ν u) b ≤ energy B u w +
        κ * ⟪N (realize B u), scalarH1ToL2 g b⟫_ℝ ∧
      shiftedPair B (raisedShift r κ hκ) u w = ⟪f, realize B w⟫_ℝ ∧
      scalarShiftedEnergy g r v b = ⟪N f, scalarH1ToL2 g b⟫_ℝ ∧
      scalarMinimalEnergy g b b + (r : ℝ) * ‖scalarH1ToL2 g b‖ ^ 2 ≤ 0 ∧ b = 0

/-- Shifted resolvent domination and every finite power, including power zero. -/
def ResolventDomination (g : SmoothRiemannianMetric I M)
    (N : CovectorL2 g → ScalarL2 g) (W : FormResolvents (baseCore g))
    (κ : ℝ) (hκ : 0 ≤ κ) : Prop :=
  let μ := riemannianVolumeMeasure I M g
  ∀ (r : PositiveShift) (f : CovectorL2 g),
    (∀ᵐ x ∂μ, N (resolvent (baseCore g) W (raisedShift r κ hκ) f) x ≤
      scalarResolvent g r r.property (N f) x) ∧
    ‖resolvent (baseCore g) W (raisedShift r κ hκ) f‖ ≤
      ‖scalarResolvent g r r.property (N f)‖ ∧
    ‖scalarResolvent g r r.property (N f)‖ ≤ (r : ℝ)⁻¹ * ‖f‖ ∧
    (∀ n : ℕ, ∀ᵐ x ∂μ,
      N (((hodgeStep g W κ hκ r) ^ n) f) x ≤ ((scalarStep g r) ^ n) (N f) x) ∧
    N (((hodgeStep g W κ hκ r) ^ 0) f) = N f

/-- Genuine whole-sequence joins on the two original physical L² carriers.
No moving-horizon or uniform-in-time limit is assumed. -/
def EulerCompatibility (g : SmoothRiemannianMetric I M)
    (W : FormResolvents (baseCore g)) (S : BoundedC0Semigroup (CovectorL2 g))
    (κ : ℝ) (hκ : 0 ≤ κ) : Prop :=
  ∀ t : PositiveShift,
    (∀ f : CovectorL2 g,
      Tendsto (fun n : ℕ => ((hodgeStep g W κ hκ (timeRate t n)) ^ (n + 1)) f)
        atTop (𝓝 (Real.exp (-κ * (t : ℝ)) • S t.val f))) ∧
    ∀ h : ScalarL2 g,
      Tendsto (fun n : ℕ => ((scalarStep g (timeRate t n)) ^ (n + 1)) h)
        atTop (𝓝 (heat g ⟨t.val, t.property.le⟩ h))

/-- Physical a.e. domination for each fixed time and datum; no simultaneous conull claim. -/
def HeatDomination (g : SmoothRiemannianMetric I M)
    (N : CovectorL2 g → ScalarL2 g) (S : BoundedC0Semigroup (CovectorL2 g)) (κ : ℝ) : Prop :=
  let μ := riemannianVolumeMeasure I M g
  (∀ f : CovectorL2 g, N (S 0 f) = N f ∧ heat g 0 (N f) = N f) ∧
  ∀ (t : NNReal) (f : CovectorL2 g),
    (∀ᵐ x ∂μ, 0 ≤ N (S (t : ℝ) f) x ∧
      N (S (t : ℝ) f) x ≤ Real.exp (κ * (t : ℝ)) * heat g t (N f) x) ∧
    ‖S (t : ℝ) f‖ ≤ Real.exp (κ * (t : ℝ)) * ‖heat g t (N f)‖ ∧
    Real.exp (κ * (t : ℝ)) * ‖heat g t (N f)‖ ≤
      Real.exp (κ * (t : ℝ)) * ‖f‖ ∧
    ‖S (t : ℝ) f‖ ≤ ‖f‖ ∧
    ∀ c : NNReal, (∀ᵐ x ∂μ, N f x ≤ (c : ℝ)) →
      ∀ᵐ x ∂μ, N (S (t : ℝ) f) x ≤ Real.exp (κ * (t : ℝ)) * (c : ℝ)

/-- One original physical tuple is fixed before every admissible Ricci shift.
The calculus is produced by the accepted Hodge realization, not a domination premise. -/
def FamilyAt (g : SmoothRiemannianMetric I M) (N : CovectorL2 g → ScalarL2 g)
    (W : FormResolvents (baseCore g)) (A : CovectorL2 g →ₗ.[ℝ] CovectorL2 g)
    (S : BoundedC0Semigroup (CovectorL2 g))
    (U : ℝ → CovectorL2 g →L[ℝ] HodgeDomain g) : Prop :=
  PhysicalNorm g N ∧ (∀ N', PhysicalNorm g N' → N' = N) ∧
  OperatorContract (baseCore g) W A ∧ ResolventContract (baseCore g) W A ∧
  HeatContract (baseCore g) W A S U ∧ PhysicalCalculus (baseCore g) W S U ∧
  ∀ (κ : ℝ) (hκ : 0 ≤ κ), RicciLower g κ →
    ∃ ν : HodgeDomain g → ScalarDomain g,
      FormNorm g κ N ν ∧ IdealTests g κ N ν ∧ MixedResolventTest g N ν W κ hκ ∧
      ResolventDomination g N W κ hκ ∧ EulerCompatibility g W S κ hκ ∧
      HeatDomination g N S κ

/-- The whole actual family; no norm, semigroup or comparison is supplied as an input. -/
def WholeContract (g : SmoothRiemannianMetric I M) : Prop :=
  CoreWeitzenbock g ∧
  ∃ (N : CovectorL2 g → ScalarL2 g) (W : FormResolvents (baseCore g))
    (A : CovectorL2 g →ₗ.[ℝ] CovectorL2 g) (S : BoundedC0Semigroup (CovectorL2 g))
    (U : ℝ → CovectorL2 g →L[ℝ] HodgeDomain g), FamilyAt g N W A S U

/-- The entire original geometric family with independent model/chart/manifold universes. -/
def GeometricFamily : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (H : Type uH) [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type uM) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M), WholeContract g

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal.Realization
open DifferentialGeometry.Geometry.Riemannian.Forms.ScalarComparison

omit [BoundarylessManifold I M] in
/-- Actual positive-part L² orthogonality and the coefficient-one mixed scalar energy. -/
theorem positive_part_pairings (g : SmoothRiemannianMetric I M) (a : ScalarDomain g) :
    scalarMinimalEnergy g a (scalarH1PosPart g a) =
      scalarMinimalEnergy g (scalarH1PosPart g a) (scalarH1PosPart g a) ∧
    ⟪scalarH1ToL2 g a, scalarH1ToL2 g (scalarH1PosPart g a)⟫_ℝ =
      ‖scalarH1ToL2 g (scalarH1PosPart g a)‖ ^ 2 := by
  let p := scalarH1PosPart g a
  let n := scalarH1NegPart g a
  have hm : ⟪scalarH1ToL2 g p, scalarH1ToL2 g n⟫_ℝ = 0 := by
    rw [L2.inner_def]
    have hzero : (fun x => ⟪scalarH1ToL2 g p x, scalarH1ToL2 g n x⟫_ℝ)
        =ᵐ[riemannianVolumeMeasure I M g] (fun _ => 0) := by
      filter_upwards [scalarH1Parts_nonneg_disjoint g a] with x hx
      simpa only [p, n, Real.inner_apply] using hx.2.2
    rw [integral_congr_ae hzero]
    simp
  have hmn : ⟪scalarH1ToL2 g n, scalarH1ToL2 g p⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact hm
  have hE : scalarMinimalEnergy g p n = 0 := by
    change ⟪p, n⟫_ℝ - ⟪scalarH1ToL2 g p, scalarH1ToL2 g n⟫_ℝ = 0
    rw [scalarH1Parts_inner, hm, sub_self]
  have hparts : a = p - n := scalarH1Parts_sub g a
  constructor
  · change scalarMinimalEnergy g a p = scalarMinimalEnergy g p p
    rw [hparts, map_sub, sub_apply,
      scalarMinimalEnergy_symm g n p, hE, sub_zero]
  · change ⟪scalarH1ToL2 g a, scalarH1ToL2 g p⟫_ℝ = ‖scalarH1ToL2 g p‖ ^ 2
    rw [hparts, map_sub, inner_sub_left, hmn, sub_zero, real_inner_self_eq_norm_sq]

/-- The genuine mixed ideal witness and both actual resolvent equations give the residual bound. -/
theorem mixed_resolvent_residual (g : SmoothRiemannianMetric I M)
    (N : CovectorL2 g → ScalarL2 g) (ν : HodgeDomain g → ScalarDomain g)
    (W : FormResolvents (baseCore g)) (κ : ℝ) (hκ : 0 ≤ κ)
    (hN : PhysicalNorm g N) (hν : FormNorm g κ N ν) (hI : IdealTests g κ N ν)
    (hW : VariationalResolvent (baseCore g) W) (r : PositiveShift) (f : CovectorL2 g)
    (b : ScalarDomain g)
    (hb : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      0 ≤ scalarH1ToL2 g b x ∧
        scalarH1ToL2 g b x ≤ N (realize (baseCore g) (W (raisedShift r κ hκ) f)) x) :
    let u := W (raisedShift r κ hκ) f
    let v := scalarVariationalSolution g r r.property (N f)
    scalarMinimalEnergy g (ν u - v) b +
      (r : ℝ) * ⟪scalarH1ToL2 g (ν u - v), scalarH1ToL2 g b⟫_ℝ ≤ 0 := by
  let u := W (raisedShift r κ hκ) f
  let v := scalarVariationalSolution g r r.property (N f)
  obtain ⟨w, ⟨hw, hE⟩, _⟩ := hI u b hb
  have hv := hW.2.1 (raisedShift r κ hκ) f w
  change energy (baseCore g) u w + ((r : ℝ) + κ) *
    ⟪realize (baseCore g) u, realize (baseCore g) w⟫_ℝ =
      ⟪f, realize (baseCore g) w⟫_ℝ at hv
  rw [hw.2] at hv
  obtain ⟨_, _, _, _, _, _, hC⟩ := hN
  have hc : ⟪f, realize (baseCore g) w⟫_ℝ ≤ ⟪N f, scalarH1ToL2 g b⟫_ℝ := by
    rw [L2.inner_def]
    simpa only [Real.inner_apply, hw.1] using (hC f (realize (baseCore g) w)).2
  have hs := scalarVariationalSolution_spec g r r.property (N f) b
  have hj := (hν.2.2.1 u).1
  change scalarMinimalEnergy g (ν u - v) b +
    (r : ℝ) * ⟪scalarH1ToL2 g (ν u - v), scalarH1ToL2 g b⟫_ℝ ≤ 0
  simp only [map_sub, sub_apply, inner_sub_left, hj]
  change scalarMinimalEnergy g (ν u) b - scalarMinimalEnergy g v b + (r : ℝ) *
    (⟪N (realize (baseCore g) u), scalarH1ToL2 g b⟫_ℝ -
      ⟪scalarH1ToL2 g v, scalarH1ToL2 g b⟫_ℝ) ≤ 0
  nlinarith



omit [BoundarylessManifold I M] in
/-- A coercive shifted scalar energy cannot vanish except at the zero vector. -/
theorem scalar_eq_zero_of_shifted_energy_le (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (a : ScalarDomain g)
    (ha : scalarMinimalEnergy g a a + r * ‖scalarH1ToL2 g a‖ ^ 2 ≤ 0) : a = 0 := by
  have he := scalarMinimalEnergy_nonneg g a
  have hz : ‖scalarH1ToL2 g a‖ = 0 := by
    by_contra hn
    have hnpos : 0 < ‖scalarH1ToL2 g a‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
    have hp := mul_pos hr (sq_pos_of_pos hnpos)
    linarith
  apply scalarH1ToL2_injective g
  rw [map_zero]
  exact norm_eq_zero.mp hz

omit [BoundarylessManifold I M] in
/-- The actual variational scalar resolvent preserves nonnegativity. -/
theorem scalar_resolvent_nonneg_ae (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (f : ScalarL2 g)
    (hf : ∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ f x) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ scalarResolvent g r hr f x := by
  let v := scalarVariationalSolution g r hr f
  let b := scalarH1PosPart g (-v)
  have hb : ∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ scalarH1ToL2 g b x := by
    filter_upwards [scalarH1PosPart_scalar g (-v)] with x hx
    exact hx.symm ▸ le_max_right _ _
  have hi : 0 ≤ ⟪f, scalarH1ToL2 g b⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_nonneg_of_ae
    filter_upwards [hf, hb] with x hx hy
    simpa only [Real.inner_apply, Pi.zero_apply] using mul_nonneg hx hy
  have hs := scalarVariationalSolution_spec g r hr f b
  have hp := positive_part_pairings g (-v)
  have hle : scalarMinimalEnergy g b b + r * ‖scalarH1ToL2 g b‖ ^ 2 ≤ 0 := by
    rw [← hp.1, ← hp.2]
    simp only [map_neg, neg_apply, inner_neg_left]
    change -scalarMinimalEnergy g v b + r * -⟪scalarH1ToL2 g v, scalarH1ToL2 g b⟫_ℝ ≤ 0
    linarith
  have hb0 := scalar_eq_zero_of_shifted_energy_le g r hr b hle
  have hp0 := scalarH1PosPart_scalar g (-v)
  change (fun x => scalarH1ToL2 g b x) =ᵐ[_] _ at hp0
  rw [hb0, map_zero] at hp0
  have hn := Lp.coeFn_neg (scalarH1ToL2 g v)
  filter_upwards [hp0, hn, Lp.coeFn_zero ℝ 2 (riemannianVolumeMeasure I M g)] with x hx hn hz
  simp only [map_neg] at hx
  rw [hn, hz] at hx
  change 0 = max (-scalarH1ToL2 g v x) 0 at hx
  change 0 ≤ scalarH1ToL2 g v x
  have hm := le_max_left (-scalarH1ToL2 g v x) 0
  linarith

/-- Nonnegative scalar data make the literal positive-part ideal test admissible. -/
theorem positiveTest_admissible (g : SmoothRiemannianMetric I M)
    (N : CovectorL2 g → ScalarL2 g) (ν : HodgeDomain g → ScalarDomain g)
    (W : FormResolvents (baseCore g)) (κ : ℝ) (hκ : 0 ≤ κ)
    (hN : PhysicalNorm g N) (hν : FormNorm g κ N ν)
    (r : PositiveShift) (f : CovectorL2 g) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      0 ≤ scalarH1ToL2 g (positiveTest g N ν W κ hκ r f) x ∧
      scalarH1ToL2 g (positiveTest g N ν W κ hκ r f) x ≤
        N (realize (baseCore g) (W (raisedShift r κ hκ) f)) x := by
  let u := W (raisedShift r κ hκ) f
  let v := scalarVariationalSolution g r r.property (N f)
  have hv := scalar_resolvent_nonneg_ae g r r.property (N f) (hN.2.2.1 f).2
  have hu := (hN.2.2.1 (realize (baseCore g) u)).2
  have hj := (hν.2.2.1 u).1
  have hp := scalarH1PosPart_scalar g (ν u - v)
  have hd := Lp.coeFn_sub (scalarH1ToL2 g (ν u)) (scalarH1ToL2 g v)
  simp only [map_sub, hj] at hp hd
  filter_upwards [hp, hd, hv, hu] with x hp hd hv hu
  change scalarH1ToL2 g (positiveTest g N ν W κ hκ r f) x = _ at hp
  rw [hp, hd]
  change 0 ≤ max (N (realize (baseCore g) u) x - scalarH1ToL2 g v x) 0 ∧
    max (N (realize (baseCore g) u) x - scalarH1ToL2 g v x) 0 ≤ N (realize (baseCore g) u) x
  exact ⟨le_max_right _ _, max_le (sub_le_self _ hv) hu⟩

/-- The actual two variational equations force the produced positive-part test to vanish. -/
theorem mixedResolventTest_contract (g : SmoothRiemannianMetric I M)
    (N : CovectorL2 g → ScalarL2 g) (ν : HodgeDomain g → ScalarDomain g)
    (W : FormResolvents (baseCore g)) (κ : ℝ) (hκ : 0 ≤ κ)
    (hN : PhysicalNorm g N) (hν : FormNorm g κ N ν) (hI : IdealTests g κ N ν)
    (hW : VariationalResolvent (baseCore g) W) : MixedResolventTest g N ν W κ hκ := by
  intro r f
  let u := W (raisedShift r κ hκ) f
  let v := scalarVariationalSolution g r r.property (N f)
  let b := positiveTest g N ν W κ hκ r f
  have hb := positiveTest_admissible g N ν W κ hκ hN hν r f
  obtain ⟨w, hw, _⟩ := hI u b hb
  have hr := mixed_resolvent_residual g N ν W κ hκ hN hν hI hW r f b hb
  have hp := positive_part_pairings g (ν u - v)
  have he : scalarMinimalEnergy g b b + (r : ℝ) * ‖scalarH1ToL2 g b‖ ^ 2 ≤ 0 := by
    change scalarMinimalEnergy g (ν u - v) b +
      (r : ℝ) * ⟪scalarH1ToL2 g (ν u - v), scalarH1ToL2 g b⟫_ℝ ≤ 0 at hr
    change scalarMinimalEnergy g (ν u - v) b = scalarMinimalEnergy g b b ∧
      ⟪scalarH1ToL2 g (ν u - v), scalarH1ToL2 g b⟫_ℝ = ‖scalarH1ToL2 g b‖ ^ 2 at hp
    rw [hp.1, hp.2] at hr
    exact hr
  refine ⟨hb, w, hw.1, hw.2, hW.2.1 _ _ _, ?_, he,
    scalar_eq_zero_of_shifted_energy_le g r r.property b he⟩
  exact scalarVariationalSolution_spec g r r.property (N f) b


omit [BoundarylessManifold I M] in
/-- Order preservation uses the actual scalar resolvent and its linearity. -/
theorem scalar_resolvent_mono_ae (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (f h : ScalarL2 g)
    (hh : ∀ᵐ x ∂riemannianVolumeMeasure I M g, f x ≤ h x) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      scalarResolvent g r hr f x ≤ scalarResolvent g r hr h x := by
  have hn : ∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ (h - f) x := by
    filter_upwards [hh, Lp.coeFn_sub h f] with x hx hs
    rw [hs]
    exact sub_nonneg.mpr hx
  have hout := scalar_resolvent_nonneg_ae g r hr (h - f) hn
  rw [map_sub] at hout
  filter_upwards [hout, Lp.coeFn_sub (scalarResolvent g r hr h)
    (scalarResolvent g r hr f)] with x hx hs
  rw [hs] at hx
  exact sub_nonneg.mp hx

/-- The vanishing literal positive-part test is the a.e. shifted resolvent inequality. -/
theorem resolvent_domination_ae (g : SmoothRiemannianMetric I M)
    (N : CovectorL2 g → ScalarL2 g) (ν : HodgeDomain g → ScalarDomain g)
    (W : FormResolvents (baseCore g)) (κ : ℝ) (hκ : 0 ≤ κ)
    (hν : FormNorm g κ N ν) (hm : MixedResolventTest g N ν W κ hκ)
    (r : PositiveShift) (f : CovectorL2 g) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      N (resolvent (baseCore g) W (raisedShift r κ hκ) f) x ≤
        scalarResolvent g r r.property (N f) x := by
  let u := W (raisedShift r κ hκ) f
  let v := scalarVariationalSolution g r r.property (N f)
  obtain ⟨_, w, _, _, _, _, _, hz⟩ := hm r f
  have hp := scalarH1PosPart_scalar g (ν u - v)
  change (fun x => scalarH1ToL2 g (positiveTest g N ν W κ hκ r f) x) =ᵐ[_] _ at hp
  rw [hz, map_zero] at hp
  have hj := (hν.2.2.1 u).1
  simp only [map_sub, hj] at hp
  have hd := Lp.coeFn_sub (N (realize (baseCore g) u)) (scalarH1ToL2 g v)
  filter_upwards [hp, hd, Lp.coeFn_zero ℝ 2 (riemannianVolumeMeasure I M g)] with x hp hd hz
  rw [hz, hd] at hp
  have hl := le_max_left (N (realize (baseCore g) u) x - scalarH1ToL2 g v x) 0
  change N (realize (baseCore g) u) x ≤ scalarH1ToL2 g v x
  change 0 = max (N (realize (baseCore g) u) x - scalarH1ToL2 g v x) 0 at hp
  linarith

/-- Domination controls the genuine physical norm without a finite-volume hypothesis. -/
theorem resolvent_domination_norm (g : SmoothRiemannianMetric I M)
    (N : CovectorL2 g → ScalarL2 g) (hN : PhysicalNorm g N)
    (u : CovectorL2 g) (h : ScalarL2 g)
    (hle : ∀ᵐ x ∂riemannianVolumeMeasure I M g, N u x ≤ h x) : ‖u‖ ≤ ‖h‖ := by
  rw [← (hN.2.2.1 u).1]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hle, (hN.2.2.1 u).2] with x hx hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hn, abs_of_nonneg (hn.trans hx)]
  exact hx


omit [BoundarylessManifold I M] in
/-- Positive scalar scaling preserves the original a.e. resolvent order. -/
theorem scalar_step_mono_ae (g : SmoothRiemannianMetric I M)
    (r : PositiveShift) (f h : ScalarL2 g)
    (hh : ∀ᵐ x ∂riemannianVolumeMeasure I M g, f x ≤ h x) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g, scalarStep g r f x ≤ scalarStep g r h x := by
  have hr := scalar_resolvent_mono_ae g r r.property f h hh
  have hf := Lp.coeFn_smul (r : ℝ) (scalarResolvent g r r.property f)
  have hh' := Lp.coeFn_smul (r : ℝ) (scalarResolvent g r r.property h)
  filter_upwards [hr, hf, hh'] with x hx hf hh
  change ((r : ℝ) • scalarResolvent g r r.property f) x ≤
    ((r : ℝ) • scalarResolvent g r r.property h) x
  rw [hf, hh]
  exact mul_le_mul_of_nonneg_left hx r.property.le

/-- One exact shifted Hodge step is dominated by the actual scalar Euler step. -/
theorem hodge_step_domination_ae (g : SmoothRiemannianMetric I M)
    (N : CovectorL2 g → ScalarL2 g) (ν : HodgeDomain g → ScalarDomain g)
    (W : FormResolvents (baseCore g)) (κ : ℝ) (hκ : 0 ≤ κ)
    (hN : PhysicalNorm g N) (hν : FormNorm g κ N ν)
    (hm : MixedResolventTest g N ν W κ hκ) (r : PositiveShift) (f : CovectorL2 g) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      N (hodgeStep g W κ hκ r f) x ≤ scalarStep g r (N f) x := by
  have hstep : N (hodgeStep g W κ hκ r f) =
      (r : ℝ) • N (resolvent (baseCore g) W (raisedShift r κ hκ) f) := by
    change N ((r : ℝ) • _) = _
    rw [hN.2.2.2.1, abs_of_pos r.property]
    rfl
  rw [hstep]
  have hh := Lp.coeFn_smul (r : ℝ)
    (N (resolvent (baseCore g) W (raisedShift r κ hκ) f))
  have hs := Lp.coeFn_smul (r : ℝ) (scalarResolvent g r r.property (N f))
  filter_upwards [resolvent_domination_ae g N ν W κ hκ hν hm r f, hh, hs] with x hx hh hs
  change ((r : ℝ) • N (resolvent (baseCore g) W (raisedShift r κ hκ) f)) x ≤
    ((r : ℝ) • scalarResolvent g r r.property (N f)) x
  rw [hh, hs]
  exact mul_le_mul_of_nonneg_left hx r.property.le

/-- Every finite power uses the same Hodge/scalar steps, including the zeroth power. -/
theorem hodge_step_pow_domination_ae (g : SmoothRiemannianMetric I M)
    (N : CovectorL2 g → ScalarL2 g) (ν : HodgeDomain g → ScalarDomain g)
    (W : FormResolvents (baseCore g)) (κ : ℝ) (hκ : 0 ≤ κ)
    (hN : PhysicalNorm g N) (hν : FormNorm g κ N ν)
    (hm : MixedResolventTest g N ν W κ hκ) (r : PositiveShift) (f : CovectorL2 g) (n : ℕ) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      N (((hodgeStep g W κ hκ r) ^ n) f) x ≤ ((scalarStep g r) ^ n) (N f) x := by
  induction n with
  | zero => simp only [pow_zero, one_apply_eq_self, le_refl, eventually_true]
  | succ n ih =>
    have h1 := hodge_step_domination_ae g N ν W κ hκ hN hν hm r
      (((hodgeStep g W κ hκ r) ^ n) f)
    have h2 := scalar_step_mono_ae g r (N (((hodgeStep g W κ hκ r) ^ n) f))
      (((scalarStep g r) ^ n) (N f)) ih
    filter_upwards [h1, h2] with x h1 h2
    simpa only [pow_succ', mul_apply_eq_comp] using h1.trans h2

/-- The full shifted-resolvent family follows from the produced mixed test. -/
theorem resolventDomination_contract (g : SmoothRiemannianMetric I M)
    (N : CovectorL2 g → ScalarL2 g) (ν : HodgeDomain g → ScalarDomain g)
    (W : FormResolvents (baseCore g)) (κ : ℝ) (hκ : 0 ≤ κ)
    (hN : PhysicalNorm g N) (hν : FormNorm g κ N ν)
    (hm : MixedResolventTest g N ν W κ hκ) : ResolventDomination g N W κ hκ := by
  intro r f
  have hp := resolvent_domination_ae g N ν W κ hκ hν hm r f
  refine ⟨hp, resolvent_domination_norm g N hN _ _ hp, ?_,
    hodge_step_pow_domination_ae g N ν W κ hκ hN hν hm r f, ?_⟩
  · simpa only [(hN.2.2.1 f).1, div_eq_mul_inv, mul_comm] using
      scalarResolvent_norm_apply_le g r r.property (N f)
  · simp only [pow_zero, one_apply_eq_self]


private theorem shift_den_pos (κ : ℝ) (hκ : 0 ≤ κ) (x : SpectralInterval) :
    0 < 1 + κ * (x : ℝ) :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hκ x.property.1)

/-- The shifted unit resolvent coordinate stays in the original compact spectral interval. -/
def shiftCoordinate (κ : ℝ) (hκ : 0 ≤ κ) : C(SpectralInterval, SpectralInterval) where
  toFun x := ⟨(x : ℝ) / (1 + κ * (x : ℝ)), by
    have hd := shift_den_pos κ hκ x
    constructor
    · exact div_nonneg x.property.1 hd.le
    · apply (div_le_one hd).2
      nlinarith [x.property.2, mul_nonneg hκ x.property.1]⟩
  continuous_toFun := Continuous.subtype_mk
    (continuous_subtype_val.div (continuous_const.add
      (continuous_const.mul continuous_subtype_val)) (fun x => ne_of_gt (shift_den_pos κ hκ x))) _

/-- The rate-r Euler factor after the coordinate shift is exactly r times R_(r+κ). -/
theorem shifted_resolvent_factor (κ : ℝ) (hκ : 0 ≤ κ) (r : ℝ)
    (x : SpectralInterval) :
    r * ((shiftCoordinate κ hκ x : SpectralInterval) : ℝ) /
        (1 + (r - 1) * ((shiftCoordinate κ hκ x : SpectralInterval) : ℝ)) =
      r * (x : ℝ) / (1 + (r + κ - 1) * (x : ℝ)) := by
  have h1 := shift_den_pos κ hκ x
  change r * ((x : ℝ) / (1 + κ * (x : ℝ))) /
      (1 + (r - 1) * ((x : ℝ) / (1 + κ * (x : ℝ)))) = _
  have he : 1 + (r - 1) * ((x : ℝ) / (1 + κ * (x : ℝ))) =
      (1 + (r + κ - 1) * (x : ℝ)) / (1 + κ * (x : ℝ)) := by
    apply (eq_div_iff (ne_of_gt h1)).2
    rw [add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ (ne_of_gt h1)]
    ring
  rw [he, ← mul_div_assoc, div_div_div_cancel_right₀ (ne_of_gt h1)]

/-- Away from the zero spectral endpoint the genuine generator coordinate gains κ. -/
theorem shifted_generator_coordinate (κ : ℝ) (hκ : 0 ≤ κ)
    (x : SpectralInterval) (hx : (x : ℝ) ≠ 0) :
    (((shiftCoordinate κ hκ x : SpectralInterval) : ℝ)⁻¹ - 1) =
      ((x : ℝ)⁻¹ - 1) + κ := by
  change ((x : ℝ) / (1 + κ * (x : ℝ)))⁻¹ - 1 = _
  rw [inv_div]
  field_simp [hx]
  ring

/-- The zero endpoint and the positive spectrum both give the exact exponential shift. -/
theorem shifted_heat_factor (κ : ℝ) (hκ : 0 ≤ κ) (t : ℝ)
    (x : SpectralInterval) :
    (if ((shiftCoordinate κ hκ x : SpectralInterval) : ℝ) = 0 then 0 else
      Real.exp (-t * ((((shiftCoordinate κ hκ x : SpectralInterval) : ℝ)⁻¹ - 1)))) =
    Real.exp (-κ * t) *
      (if (x : ℝ) = 0 then 0 else Real.exp (-t * ((x : ℝ)⁻¹ - 1))) := by
  by_cases hx : (x : ℝ) = 0
  · simp [shiftCoordinate, hx]
  · have hy : ((shiftCoordinate κ hκ x : SpectralInterval) : ℝ) ≠ 0 := by
      exact div_ne_zero hx (ne_of_gt (shift_den_pos κ hκ x))
    rw [ite_eq_right hy, ite_eq_right hx, shifted_generator_coordinate κ hκ x hx]
    rw [show -t * (((x : ℝ)⁻¹ - 1) + κ) =
      -κ * t + -t * ((x : ℝ)⁻¹ - 1) by ring, Real.exp_add]

/-- The large-frequency Yosida rate is bounded below uniformly once r ≥ K. -/
theorem yosida_tail_rate (K r y : ℝ) (hK : 0 < K) (hr : K ≤ r) (hy : K ≤ y) :
    K / 2 ≤ r * y / (r + y) := by
  have hr0 : 0 < r := lt_of_lt_of_le hK hr
  have hy0 : 0 < y := lt_of_lt_of_le hK hy
  apply (le_div_iff₀ (add_pos hr0 hy0)).2
  nlinarith [mul_nonneg (sub_nonneg.mpr hr) hy0.le,
    mul_nonneg (sub_nonneg.mpr hy) hr0.le]

/-- The bounded-frequency Yosida generator error is coefficient-one O(1/r). -/
theorem yosida_bounded_frequency_error (K r y : ℝ) (hK : 0 ≤ K) (hr : 0 < r)
    (hy0 : 0 ≤ y) (hyK : y ≤ K) :
    0 ≤ y - r * y / (r + y) ∧ y - r * y / (r + y) ≤ K ^ 2 / r := by
  have hd : 0 < r + y := add_pos_of_pos_of_nonneg hr hy0
  have he : y - r * y / (r + y) = y ^ 2 / (r + y) := by field_simp; ring
  rw [he]
  refine ⟨div_nonneg (sq_nonneg y) hd.le, ?_⟩
  calc
    y ^ 2 / (r + y) ≤ K ^ 2 / (r + y) := by
      apply div_le_div_of_nonneg_right _ hd.le
      nlinarith
    _ ≤ K ^ 2 / r := div_le_div_of_nonneg_left (sq_nonneg K) hr (by linarith)

/-- The produced bounded calculus is a continuous linear map, with the same values. -/
private def spectralCalculusCLM {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] {R : X →L[ℝ] X}
    (Φ : C(SpectralInterval, ℝ) →ₐ[ℝ] (X →L[ℝ] X)) (hΦ : RealCalculus R Φ) :
    C(SpectralInterval, ℝ) →L[ℝ] (X →L[ℝ] X) :=
  Φ.toLinearMap.mkContinuous 1 (fun f => by
    change ‖Φ f‖ ≤ 1 * ‖f‖
    rw [one_mul]
    exact hΦ.2.1 f)

/-- Composition by the shifted spectral coordinate changes the heat by exp(-κt). -/
theorem shifted_heatScalar (κ : ℝ) (hκ : 0 ≤ κ) (t : ℝ) (ht : 0 < t) :
    (PhysicalHodgeHeatScalars.heatScalar t ht).comp (shiftCoordinate κ hκ) =
      Real.exp (-κ * t) • PhysicalHodgeHeatScalars.heatScalar t ht := by
  ext x
  change PhysicalHodgeHeatScalars.heatScalar t ht (shiftCoordinate κ hκ x) =
    Real.exp (-κ * t) * PhysicalHodgeHeatScalars.heatScalar t ht x
  rw [PhysicalHodgeHeatScalars.heatScalar_apply,
    PhysicalHodgeHeatScalars.heatScalar_apply]
  exact shifted_heat_factor κ hκ t x

/-- The same physical calculus gives the genuinely shifted whole Euler limit. -/
theorem hodge_euler_shifted (g : SmoothRiemannianMetric I M)
    (W : FormResolvents (baseCore g)) (S : BoundedC0Semigroup (CovectorL2 g))
    (U : ℝ → CovectorL2 g →L[ℝ] HodgeDomain g)
    (hC : PhysicalCalculus (baseCore g) W S U)
    (κ : ℝ) (hκ : 0 ≤ κ) (t : PositiveShift) (f : CovectorL2 g) :
    Tendsto (fun n : ℕ => ((hodgeStep g W κ hκ (timeRate t n)) ^ (n + 1)) f)
      atTop (𝓝 (Real.exp (-κ * (t : ℝ)) • S t.val f)) := by
  obtain ⟨Φ, hΦ, hR, _, hH⟩ := hC
  have hres (r : PositiveShift) :
      Φ (PhysicalHodgeHeatScalars.resolventScalar r r.property) =
        resolvent (baseCore g) W r := by
    obtain ⟨q, hq, he⟩ := hR r
    have hqr : q = PhysicalHodgeHeatScalars.resolventScalar r r.property := by
      ext x
      exact hq x
    rwa [hqr] at he
  have hstep (n : ℕ) :
      Φ ((PhysicalHodgeHeatScalars.eulerScalar t t.property n).comp (shiftCoordinate κ hκ)) =
        hodgeStep g W κ hκ (timeRate t n) := by
    have he : (PhysicalHodgeHeatScalars.eulerScalar t t.property n).comp (shiftCoordinate κ hκ) =
        (timeRate t n : ℝ) • PhysicalHodgeHeatScalars.resolventScalar
          (raisedShift (timeRate t n) κ hκ) (raisedShift (timeRate t n) κ hκ).property := by
      ext x
      change (timeRate t n : ℝ) * (((shiftCoordinate κ hκ x : SpectralInterval) : ℝ) /
        (1 + ((timeRate t n : ℝ) - 1) *
          ((shiftCoordinate κ hκ x : SpectralInterval) : ℝ))) =
        (timeRate t n : ℝ) * ((x : ℝ) / (1 + ((timeRate t n : ℝ) + κ - 1) * (x : ℝ)))
      simpa only [mul_div_assoc] using
        shifted_resolvent_factor κ hκ (timeRate t n) x
    rw [he, map_smul, hres]
    rfl
  obtain ⟨h, k, hh, _, _, hheat, _⟩ := hH t
  have hhex : h = PhysicalHodgeHeatScalars.heatScalar t t.property := by
    ext x
    exact (hh x).trans (PhysicalHodgeHeatScalars.heatScalar_apply t t.property x).symm
  rw [hhex] at hheat
  have hc := (ContinuousMap.compCLM ℝ ℝ (shiftCoordinate κ hκ)).continuous.continuousAt.tendsto.comp
    (PhysicalHodgeHeatScalars.eulerScalar_tendsto t.property)
  have hf := ((ContinuousLinearMap.apply ℝ (CovectorL2 g) f).continuous.comp
    (spectralCalculusCLM Φ hΦ).continuous).continuousAt.tendsto.comp hc
  change Tendsto (fun n : ℕ => Φ (((PhysicalHodgeHeatScalars.eulerScalar t t.property n) ^
    (n + 1)).comp (shiftCoordinate κ hκ)) f) atTop
    (𝓝 (Φ ((PhysicalHodgeHeatScalars.heatScalar t t.property).comp
      (shiftCoordinate κ hκ)) f)) at hf
  have hp (n : ℕ) : ((PhysicalHodgeHeatScalars.eulerScalar t t.property n) ^ (n + 1)).comp
      (shiftCoordinate κ hκ) =
      ((PhysicalHodgeHeatScalars.eulerScalar t t.property n).comp
        (shiftCoordinate κ hκ)) ^ (n + 1) := by ext x; rfl
  have hlim : Φ ((PhysicalHodgeHeatScalars.heatScalar t t.property).comp
      (shiftCoordinate κ hκ)) f = Real.exp (-κ * (t : ℝ)) • S t.val f := by
    calc
      _ = Φ (Real.exp (-κ * (t : ℝ)) •
          PhysicalHodgeHeatScalars.heatScalar t t.property) f :=
        congrArg (fun q => Φ q f) (shifted_heatScalar κ hκ t t.property)
      _ = _ := by rw [map_smul, hheat]; rfl
  rw [hlim] at hf
  simpa only [hp, map_pow, hstep] using hf

omit [BoundarylessManifold I M] in
/-- The original scalar unit resolvent has its own real positive-contraction calculus. -/
theorem scalar_real_calculus (g : SmoothRiemannianMetric I M) :
    ∃ Φ : C(SpectralInterval, ℝ) →ₐ[ℝ] (ScalarL2 g →L[ℝ] ScalarL2 g),
      RealCalculus (scalarResolvent g 1 zero_lt_one) Φ := by
  apply realCalculusExistence
  · exact (ContinuousLinearMap.isPositive_iff _).2
      ⟨scalarResolvent_inner g 1 zero_lt_one, scalarResolvent_nonneg g 1 zero_lt_one⟩
  · simpa only [div_one] using scalarResolvent_norm_le g 1 zero_lt_one

private theorem resolvent_scalar_identity (r : ℝ) (hr : 0 < r) :
    ((1 : C(SpectralInterval, ℝ)) + (r - 1) • spectralCoordinate) *
      PhysicalHodgeHeatScalars.resolventScalar r hr = spectralCoordinate := by
  ext x
  change (1 + (r - 1) * (x : ℝ)) * ((x : ℝ) / (1 + (r - 1) * (x : ℝ))) = (x : ℝ)
  have hd : 0 < 1 + (r - 1) * (x : ℝ) := by
    by_cases h : r ≤ 1
    · linarith [mul_le_mul_of_nonpos_left x.property.2 (sub_nonpos.mpr h)]
    · linarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) x.property.1]
  exact mul_div_cancel₀ _ (ne_of_gt hd)

omit [BoundarylessManifold I M] in
/-- Every actual scalar variational resolvent is the rational image in that same calculus. -/
theorem scalar_calculus_resolvent (g : SmoothRiemannianMetric I M)
    (Φ : C(SpectralInterval, ℝ) →ₐ[ℝ] (ScalarL2 g →L[ℝ] ScalarL2 g))
    (hΦ : RealCalculus (scalarResolvent g 1 zero_lt_one) Φ)
    (r : ℝ) (hr : 0 < r) :
    Φ (PhysicalHodgeHeatScalars.resolventScalar r hr) = scalarResolvent g r hr := by
  let R := scalarResolvent g 1 zero_lt_one
  let Q := scalarResolvent g r hr
  let T : ScalarL2 g →L[ℝ] ScalarL2 g := 1 + (r - 1) • R
  let q := PhysicalHodgeHeatScalars.resolventScalar r hr
  have he : T * Φ q = R := by
    have hh := congrArg Φ (resolvent_scalar_identity r hr)
    simpa only [map_mul, map_add, map_one, map_smul, hΦ.1, T, R, q] using hh
  have hc : Commute (Φ spectralCoordinate) (Φ q) := (Commute.all spectralCoordinate q).map Φ
  have hRc : R.comp (Φ q) = (Φ q).comp R := by
    have hh := hc.eq
    rw [hΦ.1] at hh
    exact hh
  have hTc : T.comp (Φ q) = (Φ q).comp T := by
    ext x
    simp only [T, ContinuousLinearMap.comp_apply, add_apply, smul_apply,
      one_apply_eq_self, map_add, map_smul]
    rw [show R (Φ q x) = Φ q (R x) from
      congrArg (fun A : ScalarL2 g →L[ℝ] ScalarL2 g => A x) hRc]
  have hright (x : ScalarL2 g) : Φ q (T x) = R x :=
    (congrArg (fun A : ScalarL2 g →L[ℝ] ScalarL2 g => A x) hTc).symm.trans
      (congrArg (fun A : ScalarL2 g →L[ℝ] ScalarL2 g => A x) he)
  apply ContinuousLinearMap.ext
  intro f
  let y := f + (1 - r) • Q f
  have hy : R y = Q f := by
    have hh := congrArg (fun A : ScalarL2 g →L[ℝ] ScalarL2 g => A f)
      (scalarResolvent_sub g 1 r zero_lt_one hr)
    change R f - Q f = (r - 1) • R (Q f) at hh
    change R (f + (1 - r) • Q f) = Q f
    rw [map_add, map_smul, show 1 - r = -(r - 1) by ring, neg_smul, ← hh]
    abel
  have hTy : T y = f := by
    change y + (r - 1) • R y = f
    rw [hy]
    change f + (1 - r) • Q f + (r - 1) • Q f = f
    rw [add_assoc, ← add_smul, show (1 - r) + (r - 1) = 0 by ring, zero_smul, add_zero]
  calc
    Φ q f = Φ q (T y) := congrArg (fun z => Φ q z) hTy.symm
    _ = R y := hright y
    _ = Q f := hy

private theorem resolvent_den_pos (r : ℝ) (hr : 0 < r) (x : SpectralInterval) :
    0 < 1 + (r - 1) * (x : ℝ) := by
  by_cases h : r ≤ 1
  · linarith [mul_le_mul_of_nonpos_left x.property.2 (sub_nonpos.mpr h)]
  · linarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) x.property.1]

/-- The continuous actual Yosida heat multiplier on the original spectral interval. -/
def yosidaScalar (t r : ℝ) (hr : 0 < r) : C(SpectralInterval, ℝ) :=
  ⟨fun x => Real.exp (-t * (r * (1 - (x : ℝ)) / (1 + (r - 1) * (x : ℝ)))),
    Real.continuous_exp.comp (continuous_const.mul
      ((continuous_const.mul (continuous_const.sub continuous_subtype_val)).div
        (continuous_const.add (continuous_const.mul continuous_subtype_val))
        (fun x => ne_of_gt (resolvent_den_pos r hr x))))⟩

/-- Monotone Yosida generators give antitone multipliers, including the zero endpoint. -/
theorem yosidaScalar_antitone (t : ℝ) (ht : 0 ≤ t) :
    Antitone (fun r : Set.Ioi (0 : ℝ) => yosidaScalar t r r.property) := by
  intro r s hrs x
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr ht)
  apply (div_le_div_iff₀ (resolvent_den_pos r r.property x)
    (resolvent_den_pos s s.property x)).2
  have h := mul_nonneg (sub_nonneg.mpr (show (r : ℝ) ≤ s from hrs))
    (sq_nonneg (1 - (x : ℝ)))
  nlinarith

/-- The same continuous multipliers converge in the compact spectral function space. -/
theorem yosidaScalar_tendsto (t : ℝ) (ht : 0 < t) :
    Tendsto (fun r : Set.Ioi (0 : ℝ) => yosidaScalar t r r.property) atTop
      (𝓝 (PhysicalHodgeHeatScalars.heatScalar t ht)) := by
  apply ContinuousMap.tendsto_of_antitone_of_pointwise (yosidaScalar_antitone t ht.le)
  intro x
  rw [PhysicalHodgeHeatScalars.heatScalar_apply]
  have hr : Tendsto (fun r : Set.Ioi (0 : ℝ) => (r : ℝ)) atTop atTop :=
    tendsto_Ioi_atTop.mp tendsto_id
  by_cases hx : (x : ℝ) = 0
  · simp only [ite_eq_left hx]
    have hh := Real.tendsto_exp_neg_atTop_nhds_zero.comp (hr.const_mul_atTop ht)
    simpa only [yosidaScalar, ContinuousMap.coe_mk, hx, sub_zero, mul_zero, add_zero,
      mul_one, div_one, neg_mul, Function.comp_def] using hh
  · rw [ite_eq_right hx]
    have he (r : Set.Ioi (0 : ℝ)) :
        r.val * (1 - (x : ℝ)) / (1 + (r.val - 1) * (x : ℝ)) =
          (1 - (x : ℝ)) / ((x : ℝ) + (1 - (x : ℝ)) / r.val) := by
      have hd : (x : ℝ) + (1 - (x : ℝ)) / r.val =
          (1 + (r.val - 1) * (x : ℝ)) / r.val := by
        apply (eq_div_iff r.property.ne').2
        rw [add_mul, div_mul_cancel₀ _ r.property.ne']
        ring
      rw [hd, div_div_eq_mul_div, mul_comm (1 - (x : ℝ))]
    have hd : Tendsto (fun r : Set.Ioi (0 : ℝ) =>
        (x : ℝ) + (1 - (x : ℝ)) / r.val) atTop (𝓝 ((x : ℝ) + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hr)
    have hh : Tendsto (fun r : Set.Ioi (0 : ℝ) =>
        -t * ((1 - (x : ℝ)) / ((x : ℝ) + (1 - (x : ℝ)) / r.val)))
        atTop (𝓝 (-t * ((1 - (x : ℝ)) / ((x : ℝ) + 0)))) :=
      (tendsto_const_nhds.div hd (by simpa using hx)).const_mul (-t)
    have hl := Real.continuous_exp.continuousAt.tendsto.comp hh
    have hid : (1 - (x : ℝ)) / (x : ℝ) = (x : ℝ)⁻¹ - 1 := by
      rw [sub_div, one_div, div_self hx]
    simpa only [yosidaScalar, ContinuousMap.coe_mk, he, add_zero, hid, Function.comp_def] using hl

/-- The pointwise multiplier is the actual Banach-algebra exponential of the Yosida generator. -/
theorem yosidaScalar_eq_exp (t r : ℝ) (hr : 0 < r) :
    yosidaScalar t r hr = NormedSpace.exp ((-t) •
      (r • (1 - r • PhysicalHodgeHeatScalars.resolventScalar r hr))) := by
  ext x
  have he := NormedSpace.map_exp (ContinuousMap.evalAlgHom ℝ ℝ x)
    (continuous_eval_const x) ((-t) •
      (r • (1 - r • PhysicalHodgeHeatScalars.resolventScalar r hr)))
  change _ = (NormedSpace.exp ((-t) •
    (r • (1 - r • PhysicalHodgeHeatScalars.resolventScalar r hr)))) x
  change (NormedSpace.exp ((-t) •
      (r • (1 - r • PhysicalHodgeHeatScalars.resolventScalar r hr)))) x =
    NormedSpace.exp (-t * (r * (1 - r * ((x : ℝ) /
      (1 + (r - 1) * (x : ℝ)))))) at he
  rw [he]
  change Real.exp (-t * (r * (1 - (x : ℝ)) / (1 + (r - 1) * (x : ℝ)))) =
    NormedSpace.exp (-t * (r * (1 - r * ((x : ℝ) / (1 + (r - 1) * (x : ℝ))))))
  rw [← Real.exp_eq_exp_ℝ]
  congr 2
  symm
  apply (eq_div_iff (ne_of_gt (resolvent_den_pos r hr x))).2
  rw [mul_assoc, sub_mul, one_mul, mul_assoc,
    div_mul_cancel₀ _ (ne_of_gt (resolvent_den_pos r hr x))]
  ring

omit [BoundarylessManifold I M] in
/-- The named full-domain scalar approximation is the actual exponential on physical scalar L². -/
theorem scalar_heatApprox_eq_exp (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (t : NNReal) :
    DifferentialGeometry.ComplexDifferential.SNCCanonicalScalarHeat.heatApprox g r hr t =
      NormedSpace.exp ((-(t : ℝ)) • (r • (1 - r • scalarResolvent g r hr))) := by
  let e := (LinearIsometryEquiv.ofTop _ _
    (scalarRelativeL2Domain_univ g)).toContinuousLinearEquiv
  let : NormedAlgebra ℚ (scalarRelativeL2Domain g univ →L[ℝ]
      scalarRelativeL2Domain g univ) := .restrictScalars ℚ ℝ _
  let : NormedAlgebra ℚ (ScalarL2 g →L[ℝ] ScalarL2 g) := .restrictScalars ℚ ℝ _
  have hR : e.conjContinuousAlgEquiv (scalarRelativeImageResolvent g univ r hr) =
      scalarResolvent g r hr := by
    apply ContinuousLinearMap.ext
    intro f
    change scalarRelativeResolvent g univ r hr
      ((LinearIsometryEquiv.ofTop _ _ (scalarRelativeL2Domain_univ g)).symm f) = _
    simp only [scalarRelativeResolvent_univ, LinearIsometryEquiv.ofTop_symm_apply_coe]
  have hp (f : ScalarL2 g) :
      (scalarRelativeL2Domain g univ).orthogonalProjectionOnto f = e.symm f := by
    simpa only [e, LinearIsometryEquiv.coe_symm_toContinuousLinearEquiv,
      LinearIsometryEquiv.ofTop_symm_apply_coe] using
      (scalarRelativeL2Domain g univ).orthogonalProjectionOnto_mem_subspace_eq_self
        (e.symm f)
  have he : DifferentialGeometry.ComplexDifferential.SNCCanonicalScalarHeat.heatApprox g r hr t =
      e.conjContinuousAlgEquiv (scalarRelativeL2BoundedEvolution g univ r hr t) := by
    ext f
    simp only [DifferentialGeometry.ComplexDifferential.SNCCanonicalScalarHeat.heatApprox,
      ContinuousLinearMap.comp_apply, hp]
    rfl
  rw [he, scalarRelativeL2BoundedEvolution,
    NormedSpace.map_exp _ e.conjContinuousAlgEquiv.continuous]
  change NormedSpace.exp (e.conjContinuousAlgEquiv ((-(t : ℝ)) •
    (r • (1 - r • scalarRelativeImageResolvent g univ r hr)))) = _
  rw [map_smul, map_smul, map_sub, map_one, map_smul, hR]

omit [BoundarylessManifold I M] in
/-- The same calculus identifies the original named scalar heat through its produced
Yosida limit. -/
theorem scalar_calculus_heat (g : SmoothRiemannianMetric I M)
    (Φ : C(SpectralInterval, ℝ) →ₐ[ℝ] (ScalarL2 g →L[ℝ] ScalarL2 g))
    (hΦ : RealCalculus (scalarResolvent g 1 zero_lt_one) Φ)
    (t : ℝ) (ht : 0 < t) :
    Φ (PhysicalHodgeHeatScalars.heatScalar t ht) = heat g ⟨t, ht.le⟩ := by
  let : NormedAlgebra ℚ (ScalarL2 g →L[ℝ] ScalarL2 g) := .restrictScalars ℚ ℝ _
  have happrox (r : ℝ) (hr : 0 < r) : Φ (yosidaScalar t r hr) =
      DifferentialGeometry.ComplexDifferential.SNCCanonicalScalarHeat.heatApprox
        g r hr ⟨t, ht.le⟩ := by
    rw [yosidaScalar_eq_exp,
      NormedSpace.map_exp Φ (show Continuous Φ from (spectralCalculusCLM Φ hΦ).continuous),
      map_smul, map_smul, map_sub, map_one, map_smul,
      scalar_calculus_resolvent g Φ hΦ]
    exact (scalar_heatApprox_eq_exp g r hr (⟨t, ht.le⟩ : NNReal)).symm
  apply ContinuousLinearMap.ext
  intro f
  have hleft := ((ContinuousLinearMap.apply ℝ (ScalarL2 g) f).continuous.comp
    (spectralCalculusCLM Φ hΦ).continuous).continuousAt.tendsto.comp (yosidaScalar_tendsto t ht)
  have hright :=
    (DifferentialGeometry.ComplexDifferential.SNCCanonicalScalarHeat.tendstoUniformlyOn_heatApprox
      g f ⟨t, ht.le⟩).tendsto_at
      (show (⟨t, ht.le⟩ : NNReal) ∈ Iic ⟨t, ht.le⟩ from Set.mem_Iic.mpr (le_refl _))
  apply tendsto_nhds_unique hleft
  convert hright using 1
  funext r
  exact congrArg (fun A : ScalarL2 g →L[ℝ] ScalarL2 g => A f) (happrox r r.property)

omit [BoundarylessManifold I M] in
/-- The genuine scalar backward-Euler powers converge to the actual named full-domain heat. -/
theorem scalar_euler (g : SmoothRiemannianMetric I M) (t : PositiveShift) (f : ScalarL2 g) :
    Tendsto (fun n : ℕ => ((scalarStep g (timeRate t n)) ^ (n + 1)) f)
      atTop (𝓝 (heat g ⟨t, le_of_lt t.property⟩ f)) := by
  obtain ⟨Φ, hΦ⟩ := scalar_real_calculus g
  have hstep (n : ℕ) : Φ (PhysicalHodgeHeatScalars.eulerScalar t t.property n) =
      scalarStep g (timeRate t n) := by
    change Φ ((timeRate t n : ℝ) •
      PhysicalHodgeHeatScalars.resolventScalar (timeRate t n) (timeRate t n).property) = _
    exact (map_smul Φ (timeRate t n : ℝ) _).trans
      (congrArg (fun A : ScalarL2 g →L[ℝ] ScalarL2 g => (timeRate t n : ℝ) • A)
        (scalar_calculus_resolvent g Φ hΦ (timeRate t n) (timeRate t n).property))
  have hf := ((ContinuousLinearMap.apply ℝ (ScalarL2 g) f).continuous.comp
    (spectralCalculusCLM Φ hΦ).continuous).continuousAt.tendsto.comp
      (PhysicalHodgeHeatScalars.eulerScalar_tendsto t.property)
  change Tendsto (fun n : ℕ => Φ ((PhysicalHodgeHeatScalars.eulerScalar t t.property n) ^
    (n + 1)) f) atTop (𝓝 (Φ (PhysicalHodgeHeatScalars.heatScalar t t.property) f)) at hf
  have hh := scalar_calculus_heat g Φ hΦ t t.property
  rw [hh] at hf
  simpa only [map_pow, hstep] using hf

/-- Both actual whole Euler limits, without adding a convergence premise. -/
theorem eulerCompatibility_contract (g : SmoothRiemannianMetric I M)
    (W : FormResolvents (baseCore g)) (S : BoundedC0Semigroup (CovectorL2 g))
    (U : ℝ → CovectorL2 g →L[ℝ] HodgeDomain g)
    (hC : PhysicalCalculus (baseCore g) W S U) (κ : ℝ) (hκ : 0 ≤ κ) :
    EulerCompatibility g W S κ hκ :=
  fun t => ⟨hodge_euler_shifted g W S U hC κ hκ t, scalar_euler g t⟩

omit [BoundarylessManifold I M] in
/-- The named scalar heat is contractive on its original physical L² carrier. -/
theorem scalar_heat_norm_le (g : SmoothRiemannianMetric I M) (t : NNReal)
    (f : ScalarL2 g) : ‖heat g t f‖ ≤ ‖f‖ := by
  by_cases ht : (t : ℝ) = 0
  · have hz : t = 0 := NNReal.coe_eq_zero.mp ht
    rw [hz, DifferentialGeometry.ComplexDifferential.SNCCanonicalScalarHeat.heat_zero]
  · have ht0 : 0 < (t : ℝ) := lt_of_le_of_ne t.property (Ne.symm ht)
    obtain ⟨Φ, hΦ⟩ := scalar_real_calculus g
    have hh := scalar_calculus_heat g Φ hΦ t ht0
    have hn : ‖PhysicalHodgeHeatScalars.heatScalar t ht0‖ ≤ 1 :=
      (ContinuousMap.norm_le _ zero_le_one).2 fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (PhysicalHodgeHeatScalars.heatScalar_mem t ht0 x).1]
        exact (PhysicalHodgeHeatScalars.heatScalar_mem t ht0 x).2
    have hΦn : ‖Φ (PhysicalHodgeHeatScalars.heatScalar t ht0)‖ ≤ 1 := (hΦ.2.1 _).trans hn
    have he : (⟨(t : ℝ), ht0.le⟩ : NNReal) = t := Subtype.ext rfl
    rw [he] at hh
    rw [← hh]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hΦn (norm_nonneg f))

/-- Closed physical L² order passes the finite-step inequality to the actual heat limits. -/
theorem shifted_heat_domination_ae (g : SmoothRiemannianMetric I M)
    (N : CovectorL2 g → ScalarL2 g) (W : FormResolvents (baseCore g))
    (S : BoundedC0Semigroup (CovectorL2 g)) (κ : ℝ) (hκ : 0 ≤ κ)
    (hN : PhysicalNorm g N) (hR : ResolventDomination g N W κ hκ)
    (hE : EulerCompatibility g W S κ hκ) (t : PositiveShift) (f : CovectorL2 g) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      N (S t.val f) x ≤ Real.exp (κ * (t : ℝ)) * heat g ⟨t.val, t.property.le⟩ (N f) x := by
  have hl := hN.1.continuous.continuousAt.tendsto.comp ((hE t).1 f)
  have hr := (hE t).2 (N f)
  have hle : N (Real.exp (-κ * (t : ℝ)) • S t.val f) ≤
      heat g ⟨t.val, t.property.le⟩ (N f) := by
    apply le_of_tendsto_of_tendsto hl hr
    exact Eventually.of_forall fun n => (Lp.coeFn_le _ _).mp
      ((hR (timeRate t n) f).2.2.2.1 (n + 1))
  rw [hN.2.2.2.1, abs_of_pos (Real.exp_pos _)] at hle
  have hae := (Lp.coeFn_le _ _).mpr hle
  filter_upwards [hae, Lp.coeFn_smul (Real.exp (-κ * (t : ℝ))) (N (S t.val f))]
    with x hx hs
  rw [hs, Pi.smul_apply, smul_eq_mul] at hx
  have hp := mul_le_mul_of_nonneg_left hx (Real.exp_pos (κ * (t : ℝ))).le
  have hc : Real.exp (κ * (t : ℝ)) * Real.exp (-κ * (t : ℝ)) = 1 := by
    rw [← Real.exp_add, show κ * (t : ℝ) + -κ * (t : ℝ) = 0 by ring, Real.exp_zero]
  simpa only [← mul_assoc, hc, one_mul] using hp

/-- The actual physical norm is dominated at each fixed time, including zero. -/
theorem heat_domination_ae (g : SmoothRiemannianMetric I M)
    (N : CovectorL2 g → ScalarL2 g) (W : FormResolvents (baseCore g))
    (S : BoundedC0Semigroup (CovectorL2 g)) (κ : ℝ) (hκ : 0 ≤ κ)
    (hN : PhysicalNorm g N) (hR : ResolventDomination g N W κ hκ)
    (hE : EulerCompatibility g W S κ hκ) (t : NNReal) (f : CovectorL2 g) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      0 ≤ N (S (t : ℝ) f) x ∧
        N (S (t : ℝ) f) x ≤ Real.exp (κ * (t : ℝ)) * heat g t (N f) x := by
  by_cases ht : (t : ℝ) = 0
  · have hz : t = 0 := NNReal.coe_eq_zero.mp ht
    subst t
    simpa only [NNReal.coe_zero, S.apply_zero, ContinuousLinearMap.id_apply,
      mul_zero, Real.exp_zero, one_mul,
      DifferentialGeometry.ComplexDifferential.SNCCanonicalScalarHeat.heat_zero, le_refl,
      and_true] using (hN.2.2.1 f).2
  · have ht0 : 0 < (t : ℝ) := lt_of_le_of_ne t.property (Ne.symm ht)
    have hh := shifted_heat_domination_ae g N W S κ hκ hN hR hE ⟨t, ht0⟩ f
    have he : (⟨(t : ℝ), ht0.le⟩ : NNReal) = t := Subtype.ext rfl
    rw [he] at hh
    filter_upwards [(hN.2.2.1 (S t f)).2, hh] with x hx hy
    exact ⟨hx, hy⟩

private theorem heatDomination_contract_of_bound (g : SmoothRiemannianMetric I M)
    (N : CovectorL2 g → ScalarL2 g) (W : FormResolvents (baseCore g))
    (S : BoundedC0Semigroup (CovectorL2 g)) (κ : ℝ) (hκ : 0 ≤ κ)
    (hN : PhysicalNorm g N) (hR : ResolventDomination g N W κ hκ)
    (hE : EulerCompatibility g W S κ hκ)
    (hb : ∀ (t : NNReal) (f : ScalarL2 g) (c : NNReal),
      (∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ f x ∧ f x ≤ (c : ℝ)) →
        ∀ᵐ x ∂riemannianVolumeMeasure I M g, heat g t f x ≤ (c : ℝ)) :
    HeatDomination g N S κ := by
  refine ⟨?_, ?_⟩
  · intro f
    simp only [S.apply_zero, ContinuousLinearMap.id_apply,
      DifferentialGeometry.ComplexDifferential.SNCCanonicalScalarHeat.heat_zero, and_self]
  · intro t f
    have hae := heat_domination_ae g N W S κ hκ hN hR hE t f
    refine ⟨hae, ?_, ?_, S.norm_apply_le t.property f, ?_⟩
    · rw [← (hN.2.2.1 (S t f)).1]
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [hae] with x hx
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx.1]
      exact hx.2.trans (mul_le_mul_of_nonneg_left (le_abs_self _)
        (Real.exp_pos _).le)
    · exact mul_le_mul_of_nonneg_left
        ((scalar_heat_norm_le g t (N f)).trans_eq (hN.2.2.1 f).1) (Real.exp_pos _).le
    · intro c hc
      have hi : ∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ N f x ∧ N f x ≤ (c : ℝ) := by
        filter_upwards [(hN.2.2.1 f).2, hc] with x hx hy
        exact ⟨hx, hy⟩
      filter_upwards [hae, hb t (N f) c hi] with x hx hy
      exact hx.2.trans (mul_le_mul_of_nonneg_left hy (Real.exp_pos _).le)

/-- Positive form energy prevents a stationary physical heat orbit. -/
theorem exists_heat_moves (g : SmoothRiemannianMetric I M)
    (W : FormResolvents (baseCore g)) (A : CovectorL2 g →ₗ.[ℝ] CovectorL2 g)
    (S : BoundedC0Semigroup (CovectorL2 g)) (U : ℝ → CovectorL2 g →L[ℝ] HodgeDomain g)
    (ho : OperatorContract (baseCore g) W A) (hh : HeatContract (baseCore g) W A S U)
    (u : HodgeDomain g) (hu : 0 < energy (baseCore g) u u) :
    ∃ t : ℝ, 0 < t ∧ S t (realize (baseCore g) u) ≠ realize (baseCore g) u := by
  by_contra hn
  push Not at hn
  let f := realize (baseCore g) u
  have he (t : ℝ) (ht : 0 ≤ t) : S t f = f := by
    rcases lt_or_eq_of_le ht with ht | ht
    · exact hn t ht
    · rw [← ht, S.apply_zero, ContinuousLinearMap.id_apply]
  have hd : HasDerivWithinAt (fun t : ℝ => S t f) (-(0 : CovectorL2 g)) (Ici 0) 0 := by
    have hconst := hasDerivWithinAt_const (0 : ℝ) (Ici (0 : ℝ)) f
    rw [neg_zero]
    apply hconst.congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact he t ht
    · exact he 0 (le_refl 0)
  have hg := (hh.2.2.2.2.1 f 0).mp hd
  obtain ⟨v, hv, hE⟩ := (ho.2.2.2.2.2.2.1 f 0).mp hg
  have hvu : v = u := (ScalarComparison.baseCore_spec g).2.2.1.2.2.1 hv
  have hz := hE u
  rw [hvu, inner_zero_left] at hz
  exact hu.ne' hz

omit [I.Boundaryless] [BoundarylessManifold I M] in
/-- Every nonzero physical datum stays nonzero for sufficiently small nonnegative times. -/
theorem heat_eventually_ne_zero (g : SmoothRiemannianMetric I M)
    (S : BoundedC0Semigroup (CovectorL2 g)) (f : CovectorL2 g) (hf : f ≠ 0) :
    ∀ᶠ t : NNReal in 𝓝 0, S (t : ℝ) f ≠ 0 := by
  have hc : Continuous (fun t : NNReal => S (t : ℝ) f) :=
    (S.continuousOn_apply f).comp_continuous NNReal.continuous_coe
      (fun t => t.property)
  apply hc.continuousAt.eventually_ne
  simpa only [NNReal.coe_zero, S.apply_zero, ContinuousLinearMap.id_apply] using hf

omit [BoundarylessManifold I M] in
/-- A genuine scalar zero-energy class is fixed by the named heat, via the whole Euler limit. -/
theorem scalar_heat_fixed_of_resolvents (g : SmoothRiemannianMetric I M)
    (f : ScalarL2 g)
    (hf : ∀ r : PositiveShift, scalarResolvent g r r.property f = (r : ℝ)⁻¹ • f)
    (t : NNReal) : heat g t f = f := by
  by_cases ht : (t : ℝ) = 0
  · have hz : t = 0 := NNReal.coe_eq_zero.mp ht
    subst t
    exact DifferentialGeometry.ComplexDifferential.SNCCanonicalScalarHeat.heat_zero g f
  · have ht0 : 0 < (t : ℝ) := lt_of_le_of_ne t.property (Ne.symm ht)
    have hstep (r : PositiveShift) : scalarStep g r f = f := by
      change (r : ℝ) • scalarResolvent g r r.property f = f
      rw [hf, smul_smul, mul_inv_cancel₀ r.property.ne', one_smul]
    have hp (r : PositiveShift) (n : ℕ) : (scalarStep g r ^ n) f = f := by
      induction n with
      | zero => simp only [pow_zero, one_apply_eq_self]
      | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, hstep]
    have hh := scalar_euler g ⟨t, ht0⟩ f
    have he : (⟨(t : ℝ), ht0.le⟩ : NNReal) = t := Subtype.ext rfl
    rw [he] at hh
    simp only [hp] at hh
    exact tendsto_nhds_unique hh tendsto_const_nhds

omit [BoundarylessManifold I M] in
/-- Essential scalar bounds are supplied by the accepted actual named scalar heat.
The constant is a pointwise bound, without any assertion that it lies in global L². -/
theorem scalar_heat_bound (g : SmoothRiemannianMetric I M) (t : NNReal)
    (f : ScalarL2 g) (c : NNReal)
    (hf : ∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ f x ∧ f x ≤ (c : ℝ)) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g, heat g t f x ≤ (c : ℝ) := by
  obtain ⟨d, extend, hd⟩ := ScalarOrder.staticScalarOrder (I := I) (M := M) g
  have hb := ((hd.2.1.2.1 t).2.2.1 c f)
  have hi : ∀ᵐ x ∂riemannianVolumeMeasure I M g, |f x| ≤ (c : ℝ) := by
    filter_upwards [hf] with x hx
    simpa only [abs_of_nonneg hx.1] using hx.2
  filter_upwards [hb hi] with x hx
  exact (le_abs_self _).trans hx

/-- The complete physical heat domination, including the genuine essential bound. -/
theorem heatDomination_contract (g : SmoothRiemannianMetric I M)
    (N : CovectorL2 g → ScalarL2 g) (W : FormResolvents (baseCore g))
    (S : BoundedC0Semigroup (CovectorL2 g)) (κ : ℝ) (hκ : 0 ≤ κ)
    (hN : PhysicalNorm g N) (hR : ResolventDomination g N W κ hκ)
    (hE : EulerCompatibility g W S κ hκ) : HeatDomination g N S κ :=
  heatDomination_contract_of_bound g N W S κ hκ hN hR hE (scalar_heat_bound g)

/-- One physical norm and one actual Hodge realization precede every Ricci shift.
The mixed test and both Euler limits produce domination of the named scalar heat. -/
theorem physical_hodge_scalar_domination (g : SmoothRiemannianMetric I M) :
    WholeContract g := by
  obtain ⟨hcore, N, hN, hu, hform⟩ := scalar_covector_form_comparison g
  obtain ⟨hB, hclose, hc, hg⟩ := baseCore_spec g
  obtain ⟨W, A, S, U, ho, hr, hh, hC⟩ :=
    physicalNativeContractWithCalculus (baseCore g) hB hc hg
  refine ⟨hcore, N, W, A, S, U, hN, hu, ho, hr, hh, hC, ?_⟩
  intro κ hκ hRic
  obtain ⟨ν, hν, hi⟩ := hform κ hκ hRic
  have hm := mixedResolventTest_contract g N ν W κ hκ hN hν hi hr.1
  have hR := resolventDomination_contract g N ν W κ hκ hN hν hm
  have hE := eulerCompatibility_contract g W S U hC κ hκ
  exact ⟨ν, hν, hi, hm, hR, hE, heatDomination_contract g N W S κ hκ hN hR hE⟩

/-- The entire original native geometric family, with all independent universes. -/
theorem geometricFamily : GeometricFamily.{uE, uH, uM} := by
  intro E' _ _ _ H' _ I' M' _ _ _ _ _ _ _ g
  exact physical_hodge_scalar_domination g

end DifferentialGeometry.Geometry.Riemannian.Forms.PhysicalScalarDomination
