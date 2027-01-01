/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialPole

/-! # Regularizing every admissible old value in the fixed class -/

noncomputable section

open Bundle Set Filter Manifold ComplexManifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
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
open FCapacityCanonicalApproximation FCapacityPotentialRicciFlow
open FCapacityReferenceVolumeRicciProof FCapacityPotentialRicciFlowProof
open DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow

open scoped Matrix ComplexOrder

local notation "n" => Module.finrank ℂ E
local notation "κ" => Fin n

variable {S : Type*}
private local instance (Ω : TopologicalSpace.Opens G) : MeasurableSpace Ω := borel Ω
private local instance (Ω : TopologicalSpace.Opens G) : BorelSpace Ω := ⟨rfl⟩


local notation "Sc" => C^∞⟮I, G; ℝ⟯


variable {Λ : Type*} [TopologicalSpace S]
  [CompactSpace S]

open MeasureTheory.RegularMassChart
open DifferentialGeometry.DifferentialForm (pullback)

/-- Pull the old semipositivity test back through the centered chart.
The scale sequence is supplied by the same step that uses the result. -/
theorem spatial_regularization (Ω : TopologicalSpace.Opens G) [SigmaCompactSpace Ω]
    (C : RegularMassChart Ω S n) (H : Ω → Matrix κ κ ℂ) (e : Ω → Module.Basis κ ℂ E)
    (h : SmoothRiemannianMetric I G) (P Y : Form E G 2) (A χ : Form E Ω 2)
    (b s : ℝ) (v : S → ℝ) (δ : ℕ → ℝ) :
    SpatialRegularization Ω C H e h P Y A χ b s v δ := by
  intro dense kh hb poles classes agree hs chart cv smooth nonneg hd lim
  obtain ⟨ℓ, hn, hk, low⟩ := spatial_pole Ω h P Y A χ b kh hb poles
    (fun t ht => (classes t ⟨ht.1.le, ht.2⟩).1) (fun t ht => agree t ⟨ht.1.le, ht.2⟩)
  obtain ⟨hu, eq⟩ := centered_levi (C.atTime H s) (A + s • χ) e chart
    (v ∘ C.inclusion) smooth
  let u : C^∞⟮I, Ω; ℝ⟯ := ⟨_, hu⟩
  obtain ⟨R, size⟩ := isCompact_univ.exists_bound_of_continuousOn cv.continuousOn
  have bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |u x| ≤ B :=
    ⟨max R 0, le_max_right _ _, fun x => by
      change |v (C.inclusion x)| ≤ max R 0
      simpa only [Real.norm_eq_abs] using (size (C.inclusion x) (mem_univ _)).trans
        (le_max_left R 0)⟩
  have test (x : Ω) : SemiposAt (pullback (Subtype.val : Ω → G) contMDiff_subtype_val
      (P + s • Y) + manifoldDdc J u u.contMDiff) x := by
    intro w
    have lift : pullback (Subtype.val : Ω → G) contMDiff_subtype_val (P + s • Y)
        x ![w,J x w] = (A + s • χ) x ![w,J x w] := by
      refine Eq.trans ?_ (agree _ hs x w)
      simp only [DifferentialForm.pullback_apply,
        ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def,
        mfderiv_subtype_val_apply]
      rw [HolomorphicPullbackHarmonic.canonicalJ_restrictOpen]
      rfl
    rw [form_add_apply, lift]
    exact (mul_nonneg two_pos.le (nonneg x _)).trans_eq (eq x w).symm
  obtain ⟨r, bd, conv, localEq, prev⟩ := spatial_old Ω h (P + s • Y) u ℓ δ dense kh
    (classes _ hs).1 (classes _ hs).2 bound test hn hk low hd lim
  exact ⟨r, bd, conv, ⟨ℓ, localEq⟩, prev⟩


end MMPCheck.Projective
end
