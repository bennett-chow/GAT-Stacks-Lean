/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import CompactStepInputs

/-! # From a regularized discrepancy formula to the compact smoothing estimates -/

noncomputable section

open Bundle Set Filter Manifold ComplexManifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.CurvedMapEnergy
open scoped Manifold ContDiff BigOperators

open MeasureTheory DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Topology ENNReal

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    {B : Type*} [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℂ, F) ∞ B]

local notation "I" => 𝓘(ℝ, E)
local notation "IF" => 𝓘(ℝ, F)

variable [T2Space G] [CompactSpace G] [T2Space B]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩
local notation "vol" => riemannianVolumeMeasure I G

open ContinuousLinearMap
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

open MixedTrace
open ComplexManifold.PotentialCurrent


open FCapacityReferenceVolumeRicciProof

variable {ι : Type*} [Fintype ι]

open private form_pos from PhysicalHeight
open private diff_eval from HeightSlot
open private smooth_weight_log invariant_ddc from SectionBounds

variable {d : ℕ} {b : Module.Basis (Fin (2 * (d + 1))) ℝ E}
    {h : SmoothRiemannianMetric 𝓘(ℝ, E) G} {A : Form E G 2} {t : ι → C^∞⟮𝓘(ℝ, E), G; ℝ⟯}
    {χ : ι → Form E G 2} {δ : ℕ → ℝ} {g : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) G}
    {u : ℕ → C^∞⟮𝓘(ℝ, E), G; ℝ⟯} {M : ℝ}

omit [Fintype ι] in
private theorem thickening_upper : CompactStep b h A t χ δ g u M →
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j, IsSemipositive11 (B • canonicalFundamentalForm h -
      (canonicalFundamentalForm (g j) - manifoldDdc J (u j) (u j).contMDiff)) := by
  intro D
  obtain ⟨C, hc, -, up⟩ := CompactFormDomination.exists_uniform_real11_domination
    h D.ref.1 A D.background.2
  obtain ⟨hh, hp⟩ := form_pos h D.ref
  let H := canonicalFundamentalForm h
  refine ⟨C + 1, by positivity, ?_⟩
  intro j
  rw [D.formula, add_sub_cancel_right]
  constructor
  · intro x v w
    simp only [diff_eval]
    change (C + 1) * H x ![J x v,J x w] - (A x ![J x v,J x w] + δ j * H x ![J x v,J x w]) =
      (C + 1) * H x ![v,w] - (A x ![v,w] + δ j * H x ![v,w])
    rw [show H x ![J x v,J x w] = H x ![v,w] from hh.2 x v w, D.background.2]
  · intro x v
    have hm := up.2 x v
    rw [diff_eval] at hm ⊢
    change 0 ≤ C * H x ![v,J x v] - A x ![v,J x v] at hm
    change 0 ≤ (C + 1) * H x ![v,J x v] - (A x ![v,J x v] + δ j * H x ![v,J x v])
    have hn : 0 ≤ H x ![v,J x v] := by
      by_cases hv : v = 0
      · subst v
        exact le_of_eq ((H x).map_coord_zero 0 rfl).symm
      exact (hp x v hv).le
    linarith [mul_nonneg (sub_nonneg.mpr (D.regular j).2.le) hn]

/-- Combine the two vanishing integrals for every fixed discrepancy
before summing. The very same R and z control the signed contraction. -/
theorem divisor_loss : CompactStep b h A t χ δ g u M → 0 ≤ M →
    ∀ a : ι → ℝ, DivisorLoss t χ a δ g := by
  intro D hm a
  let H := canonicalFundamentalForm h
  obtain ⟨hh, hp⟩ := form_pos h D.ref
  have hnn (x : G) (v : TangentSpace I x) : 0 ≤ H x ![v,J x v] := by
    by_cases hv : v = 0
    · subst v
      exact le_of_eq ((H x).map_coord_zero 0 rfl).symm
    exact (hp x v hv).le
  obtain ⟨B, hb, upper⟩ := thickening_upper D
  choose C hc bounds using fun i => section_bounds h (t i) (χ i) D.ref (D.sectionLaw i)
  let z (j : ℕ) (i : ι) (x : G) := C i * (δ j / (δ j + t i x))
  have hz (j : ℕ) (i : ι) (x : G) : 0 ≤ z j i x :=
    mul_nonneg (hc i).le (div_nonneg (D.regular j).1.le
      (add_nonneg (D.regular j).1.le ((D.sectionLaw i).2.1 x)))
  let p (j : ℕ) (i : ι) : C^∞⟮I, G; ℝ⟯ :=
    ⟨fun y => Real.log (δ j + t i y),
      smooth_weight_log _ (D.sectionLaw i).2.1 (D.regular j).1⟩
  let R (j : ℕ) (i : ι) := χ i + manifoldDdc J (p j i) (p j i).contMDiff
  have val (j : ℕ) (i : ι) (x : G) (v w : TangentSpace I x) : R j i x ![v,w] =
      χ i x ![v,w] + localDdc (fun y => Real.log (δ j + t i y)) x v w := by
    change χ i x ![v,w] + manifoldDdc J (p j i) (p j i).contMDiff x ![v,w] = _
    rw [manifoldDdc_eq_localDdc]
    rfl
  have inv (i : ι) (j : ℕ) (x : G) (v w : TangentSpace I x) :
      R j i x ![J x v,J x w] = R j i x ![v,w] := by
    let T := manifoldDdc J (p j i) (p j i).contMDiff
    change χ i x ![J x v,J x w] + T x ![J x v,J x w] = χ i x ![v,w] + T x ![v,w]
    rw [(D.sectionLaw i).1.2, show T x ![J x v,J x w] = T x ![v,w] from
      invariant_ddc (p j i).contMDiff x v w]
  have lo (j : ℕ) (i : ι) (x : G) (v : TangentSpace I x) :
      -(z j i x * H x ![v,J x v]) ≤ R j i x ![v,J x v] := by
    rw [val]
    exact (bounds i (δ j) (D.regular j).1).1 x v
  have loss (j : ℕ) := signed_loss (g j) H (R j) a (z j) hnn (hz j) (lo j)
  have left (i : ι) := vanishing_trace b A H (χ i) D.dim D.paired D.background.1 hh.1
    (D.sectionLaw i).1.1 (D.exceptional i) δ D.small g (fun j => R j i) D.kahler (inv i)
    (fun j => ⟨u j, p j i, D.formula j, rfl⟩)
  have right (i : ι) := physical_weight h (t i) δ (by rw [D.dim]; omega) D.ref
    (D.sectionLaw i).2.1 (D.null i) D.regular D.small g u B (C i) M hb (hc i).le hm
    D.kahler D.bound upper fun j => (bounds i (δ j) (D.regular j).1).2
  have zi (j : ℕ) (i : ι) : Integrable (fun x => z j i x * realTrace (g j) H x)
      (vol (g j)) := by
    simp only [z, mul_assoc]
    exact ((right i).1 j).const_mul (C i)
  have eq (j : ℕ) := (loss j).2.2 (fun i => (left i).1 j) (zi j)
  refine ⟨fun j => smoothingLoss (g j) H (R j) a (z j), fun j => (eq j).1,
    fun j => (loss j).1, ?_, ?_⟩
  · intro j x v
    have he := (loss j).2.1 x v
    simp only [val] at he
    exact he
  · simp only [fun j => (eq j).2]
    suffices tend : Tendsto (fun j => ∑ i, |a i| *
        ((∫ x, realTrace (g j) (R j i) x ∂vol (g j)) +
        2 * ∫ x, z j i x * realTrace (g j) H x ∂vol (g j))) atTop
        (𝓝 (∑ _i : ι, (0 : ℝ))) by simpa only [Finset.sum_const_zero] using tend
    refine tendsto_finsetSum _ fun i _ => ?_
    have lim := ((left i).2.add (((right i).2.const_mul (C i)).const_mul 2)).const_mul |a i|
    simp only [mul_zero, add_zero] at lim
    simp only [z, mul_assoc, integral_const_mul]
    exact lim

end MMPCheck.Projective
end
