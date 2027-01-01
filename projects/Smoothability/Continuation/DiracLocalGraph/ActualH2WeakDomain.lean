import Continuation.DiracLocalGraph.HigherWeakDomain
import Continuation.DiracLocalGraph.ActualH2Regularity
import Continuation.DiracWeakDomain.Named
import Continuation.DiracH2Faithfulness.ActualFaithfulness

/-! The weak test operator is the literal original named
opposite-chirality H1 Dirac. The forcing is represented in the original H1 space.
No smooth-only test reduction is included. -/
noncomputable section
open Bundle Set Filter MeasureTheory IndexTheory.Index
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology
namespace Smoothability.SpinSpinCCompatibility
attribute [local instance] energyResolventCompatibility_positive_norm
  energyResolventCompatibility_positive_inner energyResolventCompatibility_positive_real
  energyResolventCompatibility_negative_norm energyResolventCompatibility_negative_inner
  energyResolventCompatibility_negative_real
attribute [local instance] H1Compatibility_local_1 H1Compatibility_local_2
  H1Compatibility_local_3 H1Compatibility_local_4 H1Compatibility_local_5
  H1Compatibility_local_6 H1Compatibility_local_7 H1Compatibility_local_8
  H1Compatibility_local_9 H1Compatibility_local_10 H1Compatibility_local_11
  H1Compatibility_local_12 H1Compatibility_local_13 H1Compatibility_local_14
  H1Compatibility_local_15
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] (s : TangentSpinLift I M)
private local instance weakH2Borel : MeasurableSpace M := borel M
private local instance weakH2BorelSpace : BorelSpace M := ⟨rfl⟩
open HermitianSectionL2 HermitianSectionH1 HermitianSectionChartL2
variable {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ s.smoothFrameLiftCover.cover (b j))
attribute [local instance] positiveEnergyH1Inner positiveEnergyL2Inner
  positiveEnergyTargetInner positiveEnergyH1Complete
  negativeEnergyH1Inner negativeEnergyL2Inner negativeEnergyTargetInner negativeEnergyH1Complete


local notation "Cₛ" => spinCCocycle s.smoothFrameLiftCover
local notation "V₊" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.positiveCore Cₛ)
local notation "V₋" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.negativeCore Cₛ)
local notation "Aₛ" => spinCConnectionForms s.smoothFrameLiftCover
local notation "qₛ" => metricCoframe s.smoothFrameLiftCover
local notation "hmₛ" => spinCCocycle_matchesCoframes s.smoothFrameLiftCover
local notation "Rₛ" => spinCFrameRegularity s.smoothFrameLiftCover
local notation "D₊" => Spin4.H1Dirac4.positiveH1Dirac Cₛ Aₛ s.metric qₛ hmₛ Rₛ
  ρ a b ha hb
local notation "D₋" => Spin4.H1Dirac4.negativeH1Dirac Cₛ Aₛ s.metric qₛ hmₛ Rₛ
  ρ a b ha hb
local notation "H₊" => H1 (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ρ a b ha hb
local notation "H₋" => H1 (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb
local notation "L₊" => Spin4.PositiveL2Space Cₛ s.metric
local notation "L₋" => Spin4.NegativeL2Space Cₛ s.metric
local notation "Z₊" => HermitianSectionH2.H2 (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ρ a b ha hb
local notation "Z₋" => HermitianSectionH2.H2 (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb
local notation "i₊" => inclusion (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ρ a b ha hb
local notation "i₋" => inclusion (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb
local notation "j₊" => HermitianSectionH2.inclusion (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ρ a b ha hb
local notation "j₋" => HermitianSectionH2.inclusion (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb

/-- The maximal all-H1 weak equation with original H1 forcing is exactly
the image of the original H2 realization in the original L2 space. -/
theorem positiveNativeH2_weak_domain_iff (x : L₊) (f : H₋) :
    (∀ v : H₋, inner ℂ (D₋ v) x = inner ℂ (i₋ v) (i₋ f)) ↔
      ∃ z : Z₊, j₊ z = x ∧ positiveNativeH2Dirac s ρ a b ha hb z = f := by
  have hgraph (u : H₊) (g : H₋) :
      (∃ z : Z₊, HermitianSectionH2.toH1 I s.metric ρ a b ha hb z = u ∧
        positiveNativeH2Dirac s ρ a b ha hb z = g) ↔ D₊ u = i₋ g := by
    have he := DFunLike.congr_fun (positiveNativeH1Dirac_eq_upstream s ρ a b ha hb) u
    constructor
    · intro hz
      exact he.symm.trans ((positiveNativeH2_graph_domain_iff s ρ a b ha hb u g).mp hz)
    · intro hD
      exact (positiveNativeH2_graph_domain_iff s ρ a b ha hb u g).mpr (he.trans hD)
  exact DiracLocalGraph.higher_weak_domain_iff
    (fun x y => ∀ v : H₋, inner ℂ (D₋ v) x = inner ℂ (i₋ v) y)
    (HermitianSectionH2.toH1 (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb)
    (positiveNativeH2Dirac s ρ a b ha hb) i₊ i₋ D₊ j₊
    (fun _ => rfl)
    (fun x y => upstream_positiveH1Dirac_weak_domain_iff s ρ a b ha hb x y)
    hgraph x f

/-- The original H2 inclusion is faithful, hence this weak representative is unique. -/
theorem existsUnique_positiveNativeH2_of_weak_Dirac (x : L₊) (f : H₋)
    (hweak : ∀ v : H₋, inner ℂ (D₋ v) x = inner ℂ (i₋ v) (i₋ f)) :
    ∃! z : Z₊, j₊ z = x ∧ positiveNativeH2Dirac s ρ a b ha hb z = f :=
  DiracLocalGraph.higher_weak_domain_existsUnique j₊
    (positiveNativeH2Dirac s ρ a b ha hb)
    (positiveDonorH2Inclusion_injective s ρ a b ha hb) x f
    (positiveNativeH2_weak_domain_iff s ρ a b ha hb x f) hweak

/-- The maximal all-H1 weak equation with original H1 forcing is exactly
the image of the original H2 realization in the original L2 space. -/
theorem negativeNativeH2_weak_domain_iff (x : L₋) (f : H₊) :
    (∀ v : H₊, inner ℂ (D₊ v) x = inner ℂ (i₊ v) (i₊ f)) ↔
      ∃ z : Z₋, j₋ z = x ∧ negativeNativeH2Dirac s ρ a b ha hb z = f := by
  have hgraph (u : H₋) (g : H₊) :
      (∃ z : Z₋, HermitianSectionH2.toH1 I s.metric ρ a b ha hb z = u ∧
        negativeNativeH2Dirac s ρ a b ha hb z = g) ↔ D₋ u = i₊ g := by
    have he := DFunLike.congr_fun (negativeNativeH1Dirac_eq_upstream s ρ a b ha hb) u
    constructor
    · intro hz
      exact he.symm.trans ((negativeNativeH2_graph_domain_iff s ρ a b ha hb u g).mp hz)
    · intro hD
      exact (negativeNativeH2_graph_domain_iff s ρ a b ha hb u g).mpr (he.trans hD)
  exact DiracLocalGraph.higher_weak_domain_iff
    (fun x y => ∀ v : H₊, inner ℂ (D₊ v) x = inner ℂ (i₊ v) y)
    (HermitianSectionH2.toH1 (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ρ a b ha hb)
    (negativeNativeH2Dirac s ρ a b ha hb) i₋ i₊ D₋ j₋
    (fun _ => rfl)
    (fun x y => upstream_negativeH1Dirac_weak_domain_iff s ρ a b ha hb x y)
    hgraph x f

/-- The original H2 inclusion is faithful, hence this weak representative is unique. -/
theorem existsUnique_negativeNativeH2_of_weak_Dirac (x : L₋) (f : H₊)
    (hweak : ∀ v : H₊, inner ℂ (D₊ v) x = inner ℂ (i₊ v) (i₊ f)) :
    ∃! z : Z₋, j₋ z = x ∧ negativeNativeH2Dirac s ρ a b ha hb z = f :=
  DiracLocalGraph.higher_weak_domain_existsUnique j₋
    (negativeNativeH2Dirac s ρ a b ha hb)
    (negativeDonorH2Inclusion_injective s ρ a b ha hb) x f
    (negativeNativeH2_weak_domain_iff s ρ a b ha hb x f) hweak

end Smoothability.SpinSpinCCompatibility
