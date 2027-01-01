/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeRowHeatHessian

/-! # Restart of an interior heat witness at every later clock -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.DivergenceTheorem

/-- Identify a bounded interior heat after a smooth restart. This needs
no trace at the original source and no terminal value at the pole. -/
def nativeInteriorRestartContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S →
    ∀ (r T s B : ℝ) (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ),
    s ∈ Ioo r T →
    (∀ b ∈ Ioo s T, nativeForcingSlab S s b T ∧ nativeForcingHeat S s b T P) →
    ∀ u, nativeInteriorHeat S r T u → (∀ t ∈ Ioo r T, ∀ x, |u t x| ≤ B) →
      ∃ h : M →ᵇ ℝ, (∀ x, h x = u s x) ∧ ∀ t ∈ Ioo s T, ∀ x, P s t h x = u t x

/-- Compare on a slab strictly longer than the requested interval.
The source slice is inside the original smooth interval. -/
theorem native_interior_restart {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeInteriorRestartContract S := by
  intro hS r T s B P hs hg u hu hb
  let h := BoundedContinuousFunction.ofNormedAddCommGroup (u s)
    (u s).contMDiff.continuous B (fun x => by rw [Real.norm_eq_abs]; exact hb s hs x)
  refine ⟨h, fun _ => rfl, ?_⟩
  intro t ht x
  obtain ⟨b, htb, hbT⟩ := exists_between ht.2
  have hsb := ht.1.trans htb
  obtain ⟨v, hv, hc, hi, he, C, hC⟩ :=
    (hg b ⟨hsb, hbT⟩).2 s ⟨le_rfl, hsb⟩ h (u s) (fun _ => rfl)
  have hj : Ico s b ⊆ Ioo r T := fun _ a => ⟨hs.1.trans_le a.1, a.2.trans hbT⟩
  have hu' : nativeContinuousHeat S s b (fun z y => u z y) := by
    have hsub := Ioo_subset_Ico_self.trans hj
    refine ⟨hu.1.continuousOn.mono (prod_mono_left hj), ⟨u, ?_, fun _ _ _ => rfl⟩, ?_⟩
    · exact ⟨hu.1.mono (prod_mono_left hsub), fun z hz => hu.2 z (hsub hz)⟩
    exact fun w hw => ⟨B, fun z hz => hb z (hj ⟨hz.1.le, hz.2.trans_lt hw.2⟩)⟩
  have hv' : nativeContinuousHeat S s b (fun z y => v z y) := by
    have hk : Ioo s b ⊆ Ioo s T := Ioo_subset_Ioo_right hbT.le
    exact ⟨hc.mono (prod_mono_left Ico_subset_Icc_self),
      ⟨v, ⟨hv.1.mono (prod_mono_left hk), fun z hz => hv.2 z (hk hz)⟩, fun _ _ _ => rfl⟩,
      fun w hw => ⟨C, fun z hz => hC z ⟨hz.1, hz.2.trans hw.2.le⟩⟩⟩
  have hsl (w) (hw : w ∈ Ioo s b) : nativeForcingSlab S s w b := by
    obtain ⟨hreg, hlog⟩ := (hg w ⟨hw.1, hw.2.trans hbT⟩).1
    exact ⟨(Ico_subset_Ico_right hbT.le).trans hreg, hlog⟩
  have ha := (native_continuous_heat_trace S hS s b hsl).2
  have ht' : t ∈ Ico s b := ⟨ht.1.le, htb⟩
  rw [← he t ⟨ht.1, htb.le⟩ x]
  exact le_antisymm (((ha _ hv').2.2 _ hu').2 (fun y => (hi y).le) t ht' x)
    (((ha _ hu').2.2 _ hv').2 (fun y => (hi y).ge) t ht' x)

end DifferentialGeometry.PDE.RicciFlow
end
