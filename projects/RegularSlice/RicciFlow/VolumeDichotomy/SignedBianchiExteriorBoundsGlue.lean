/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedAxialGlobalCutoff

/-! # Compatible physical tensor patches near a compact support -/
noncomputable section
open Bundle Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- Compatible genuine tensor patches give one global smooth representative
on a neighborhood of a compact set. No oriented eigenvector is required. -/
theorem exists_bianchi_tensor_representative_near_compact {ι : Type*} {s : ℕ}
    {K Ω : Set M} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (U : ι → Set M) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x ∈ Ω, ∃ i, x ∈ U i)
    (A : ι → Tensor0SField (I := I) (M := M) ∞ s)
    (hcompat : ∀ i j x, x ∈ U i → x ∈ U j → A i x = A j x) :
    ∃ B : Tensor0SField (I := I) (M := M) ∞ s,
      ∀ i x, x ∈ K → x ∈ U i → ∀ᶠ y in 𝓝 x, B y = A i y := by
  classical
  let _ : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨V,hV,hKV,hVΩ⟩ := hK.exists_isOpen_closure_subset (hΩ.mem_nhdsSet.mpr hKΩ)
  obtain ⟨χ,hχone,hχzero,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I
    hK.isClosed (hKV.trans hV.subset_interior_closure) (n := (⊤ : ℕ∞))
  let pick (x : M) (hx : x ∈ Ω) := (hcover x hx).choose
  let raw (x : M) : Tensor0SSpace s I x :=
    if hx : x ∈ Ω then χ x • A (pick x hx) x else 0
  have hr (i : ι) (x : M) (hx : x ∈ Ω) (hi : x ∈ U i) :
      raw x = χ x • A i x := by
    dsimp only [raw]
    rw [dite_eq_left hx,hcompat (pick x hx) i x (hcover x hx).choose_spec hi]
  let _ := tensor0SBundleTopology (I := I) (M := M) s
  have hs : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel s ℝ E)) ∞ (T% raw) := by
    intro x
    by_cases hx : x ∈ Ω
    · let i := pick x hx
      have hi : x ∈ U i := (hcover x hx).choose_spec
      let B := tensor0SFieldSmulByFun ∞ (χ : M → ℝ) χ.contMDiff (A i)
      have he : (T% raw) =ᶠ[𝓝 x] (T% fun y => B y) := by
        filter_upwards [hΩ.mem_nhds hx,(hU i).mem_nhds hi] with y hy hyi
        apply congrArg (fun v => TotalSpace.mk y v)
        exact hr i y hy hyi
      exact B.contMDiff.contMDiffAt.congr_of_eventuallyEq he
    · have hxc : x ∉ closure V := fun h => hx (hVΩ h)
      have he : (T% raw) =ᶠ[𝓝 x]
          (T% fun y => (0 : Tensor0SField (I := I) (M := M) ∞ s) y) := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxc] with y hy
        apply congrArg (fun v => TotalSpace.mk y v)
        dsimp only [raw]
        split_ifs <;> simp only [hχzero y hy,zero_smul,ContMDiffSection.coe_zero,Pi.zero_apply]
      exact (0 : Tensor0SField (I := I) (M := M) ∞ s).contMDiff.contMDiffAt.congr_of_eventuallyEq he
  refine ⟨⟨raw,hs⟩,?_⟩
  intro i x hx hi
  have hχ : ∀ᶠ y in 𝓝 x, χ y = 1 := hχone.filter_mono (nhds_le_nhdsSet hx)
  filter_upwards [hχ,hΩ.mem_nhds (hKΩ hx),(hU i).mem_nhds hi] with y hy hyΩ hyi
  change raw y = A i y
  rw [hr i y hyΩ hyi,hy,one_smul]

end RicciFlow.VolumeDichotomy
