/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialRegularization

/-! # One sequence for the physical implicit step -/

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


variable {Λ : Type*} [TopologicalSpace S] [MeasurableSpace S]
  [CompactSpace S]

open MeasureTheory.RegularMassChart
open private closed_add closed_smul from RicciFlow.Analysis.Complex.LocalPotentialEnergyConvergence

omit [FiniteDimensional ℂ F] [T2Space B] in
/-- Thicken the background and regularize the old value at identical
scales. The old value goes into the prescribed exponent with a minus
sign. There is no scalar renormalization after solving. -/
theorem spatial_supply (Ω : TopologicalSpace.Opens G) [SigmaCompactSpace Ω]
    (C : RegularMassChart Ω S n) (H : Ω → Matrix κ κ ℂ) (e : Ω → Module.Basis κ ℂ E)
    (h : SmoothRiemannianMetric I G) (P Y : Form E G 2) (A χ : Form E Ω 2)
    (k : SmoothRiemannianMetric IF B) (f : G → B)
    {ι : Type*} [Fintype ι] (D : ι → Sc) (a : ι → ℝ) (q : Sc)
    (L : Λ → Real.LeviMean S) (b s t : ℝ) (v : S → ℝ) :
    SpatialSupply Ω C H e h P Y A χ k f D a q L b s t v := by
  intro dense kh hb poles classes agree hs chart cv smooth nonneg hst ht nn inject solve estimates
  let δ := fun j : ℕ => 1 / (((j + 1 : ℕ) : ℝ) + 1)
  have hd (j : ℕ) : δ j ∈ Ioo (0 : ℝ) 1 := by
    unfold δ
    refine ⟨by positivity, (div_lt_one (by positivity)).mpr ?_⟩
    exact lt_add_of_pos_left _ (by positivity)
  have lim : Tendsto δ atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  obtain ⟨r, old⟩ := spatial_regularization Ω C H e h P Y A χ b s v δ dense kh hb poles
    classes agree hs chart cv smooth nonneg (fun j => (hd j).1) lim
  let l := (2 * (t - s))⁻¹
  have hl : 0 < l := inv_pos.mpr (mul_pos two_pos (sub_pos.mpr hst))
  let β := canonicalFundamentalForm h
  have base := native_disc_class_bounds h isCompact_univ kh
  have closed : IsClosedReal11 β := ⟨kh.2, base.1⟩
  obtain ⟨cl, sem⟩ := classes t ⟨hs.1.trans hst.le, ht⟩
  have step (j : ℕ) : ∃ (g : SmoothRiemannianMetric I G) (u : Sc),
      CanonicalKahlerPotential.IsKahler g ∧
      canonicalFundamentalForm g = P + t • Y + δ j • β + manifoldDdc J u u.contMDiff ∧
      kahlerVolume g = (kahlerVolume h).withDensity (fun x =>
        ENNReal.ofReal (Real.exp (smoothExponent D a (δ j) l q u (r j) x))) := by
    have pos (x : G) : PosAt (P + t • Y + δ j • β) x := by
      intro w hw
      rw [form_add_apply, form_smul_apply]
      exact add_pos_of_nonneg_of_pos (sem.2 x w) (mul_pos (hd j).1 (base.2.1 x w hw))
    let z : Sc := ⟨_, (smooth_exponent_ddc D a (δ j) l q 0 (r j) (hd j).1 nn).1⟩
    obtain ⟨g, u, kg, form, mass⟩ :=
      solve _ (closed_add _ _ cl (closed_smul _ β closed)) pos l hl z
    refine ⟨g, u, kg, form, mass.trans ?_⟩
    congr 1
    funext x
    have hz : l * u x + z x = smoothExponent D a (δ j) l q u (r j) x := by
      change l * u x + (l * (0 - r j x) + q x + ∑ i, a i * Real.log (δ j + D i x)) = _
      unfold smoothExponent
      ring
    rw [hz]
  choose g u kg form mass using step
  let V := fun j => Function.extend C.inclusion (fun x : Ω => u j x.val) (0 : S → ℝ)
  refine ⟨V, δ, g, u, r, hd, lim, old.1, old.2.1, kg, form, mass, ?_, ?_,
    estimates δ g u r hd lim old kg form mass⟩
  · intro j x w
    exact (neg_nonpos.mpr (mul_nonneg (hd j).1.le
      (metric_inner_self_nonneg k _ _))).trans (old.2.2.2 j x w)
  exact fun j x => (inject.extend_apply (fun y : Ω => u j y.val) (0 : S → ℝ) x).symm


end MMPCheck.Projective
end
