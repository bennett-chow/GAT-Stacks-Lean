import IndexTheory.Geometry.ClosedSignatureGraphL2Faithful
import IndexTheory.Analysis.LeviFixedGraph
import IndexTheory.Analysis.LeviCoreHarmonic

/-! # Faithfulness of L² on physical closed signature graphs -/
noncomputable section
open Classical Set Bundle Manifold DifferentialGeometry TopologicalSpace MeasureTheory Filter
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology BoundedContinuousFunction InnerProductSpace
namespace IndexTheory
open Collar

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [SigmaCompactSpace M]
  (W : Whitney.Data (EuclideanSpace ℝ (Fin 4)) M)
  (K : Set M) [CompactSpace K]
  (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)

local notation "FormsM" => DifferentialForm (𝓡 4) M 0 × DifferentialForm (𝓡 4) M 1 ×
  DifferentialForm (𝓡 4) M 2 × DifferentialForm (𝓡 4) M 3 × DifferentialForm (𝓡 4) M 4
local notation "Sections" => K →ᵇ Whitney.FormFibre4 W.n
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "μM" => riemannianVolumeMeasure (I := 𝓡 4) (M := M) g
local notation "μK" => Measure.comap (Subtype.val : K → M) μM
private local instance : IsFiniteMeasure μK := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  let := IsFiniteMeasureOnCompacts.comap' μM
    (continuous_subtype_val : Continuous (Subtype.val : K → M))
    (MeasurableEmbedding.subtype_coe hK.isClosed.measurableSet)
  infer_instance
private local instance fixedGraphFinDimAlt (n k : ℕ) :
    FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ (EuclideanSpace ℝ (Fin n)))).finiteDimensional_of_finite
private local instance fixedGraphFinDimFibre (n : ℕ) : FiniteDimensional ℝ (Whitney.FormFibre4 n) :=
  inferInstanceAs (FiniteDimensional ℝ ((EuclideanSpace ℝ (Fin n) [⋀^Fin 0]→L[ℝ] ℝ) ×
    (EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ) × (EuclideanSpace ℝ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ) ×
      (EuclideanSpace ℝ (Fin n) [⋀^Fin 3]→L[ℝ] ℝ) × (EuclideanSpace ℝ (Fin n) [⋀^Fin 4]→L[ℝ] ℝ)))
local notation "hP" => posPairing_augPair W g (continuous_subtype_val : Continuous (Subtype.val : K → M))
local notation "J" => LeviL2.toLpB hP μK
local notation "H" => Lp (FibreTransport.Fib (Whitney.FormFibre4 W.n)) 2 μK


private local instance : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 4) M
private local instance : SecondCountableTopology M :=
  ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 4)) M

variable {Q R QL R' RL : ℝ → K → K → (Whitney.FormFibre4 W.n →L[ℝ] Whitney.FormFibre4 W.n)}
  {T a b β a' : ℝ}

/-- Corrected heat fixed vectors are linearly equivalent to the zero part of the actual closed
smooth signature graph. The equivalence preserves the canonical transported L² representative. -/
theorem exists_heatFixedSpaceEquiv_zeroSignatureGraph
    (A : Submodule ℝ FormsM) (hK : K ⊆ closure (_root_.interior K))
    (Hq : Volterra.ParametrixHyp μK Q R T a b β)
    (C : LeviHeat.CoreHyp μK Hq (fun x : K => augPair W g x) QL R' RL
      (A.map (squaredSignatureGraph W K g o)) a')
    {τ : ℝ} (hτ : τ ∈ Ioo 0 (T/2)) (hτT : τ ∈ Ioo 0 T) :
    ∃ e : Module.End.eigenspace (LeviL2.heatOp μK hP Hq hτT).toLinearMap 1 ≃ₗ[ℝ]
      ((A.map (squaredSignatureGraph W K g o)).topologicalClosure.comap
        (LinearMap.inl ℝ Sections Sections)),
      ∀ f, J (e f) = (f : H) := by
  let G := (A.map (squaredSignatureGraph W K g o)).topologicalClosure.comap
    (LinearMap.inl ℝ Sections Sections)
  let E := Module.End.eigenspace (LeviL2.heatOp μK hP Hq hτT).toLinearMap 1
  have hfixed (u : G) : J u ∈ E := by
    apply Module.End.mem_eigenspace_iff.mpr
    rw [one_smul]
    exact LeviL2.heatOp_fixed_of_mem_closed_core μK hP Hq C u
      (by
        have hu := u.property
        change ((u : Sections),0) ∈ (A.map (squaredSignatureGraph W K g o)).topologicalClosure at hu
        simpa only [Submodule.span_eq] using hu) hτ hτT
  let L : G →ₗ[ℝ] E :=
    { toFun := fun u => ⟨J u,hfixed u⟩
      map_add' := fun u v => Subtype.ext (map_add J (u : Sections) (v : Sections))
      map_smul' := fun r u => Subtype.ext (map_smul J r (u : Sections)) }
  have hL : Function.Injective L := by
    intro u v huv
    have hz : J ((u : Sections) - v) = 0 := by
      rw [map_sub,sub_eq_zero]
      exact congrArg Subtype.val huv
    have hmem : ((u : Sections) - v,0) ∈
        (A.map (squaredSignatureGraph W K g o)).topologicalClosure := by
      have hh := (u-v).property
      exact hh
    exact Subtype.ext (sub_eq_zero.mp
      (eq_zero_of_toLpB_eq_zero_of_mem_squaredGraphClosure W K g o A hmem hK hz))
  have hsurj : Function.Surjective L := by
    intro f
    have hf : LeviL2.heatOp μK hP Hq hτT f = f := by
      have hh := Module.End.mem_eigenspace_iff.mp f.property
      change LeviL2.heatOp μK hP Hq hτT (f : H) = (1 : ℝ) • (f : H) at hh
      rw [one_smul] at hh
      exact hh
    obtain ⟨u,hfu,hu⟩ := LeviL2.fixed_rep_mem_closed_core μK hP Hq C hτ hτT f hf
    have huG : u ∈ G := by
      change (u,0) ∈ (A.map (squaredSignatureGraph W K g o)).topologicalClosure
      simpa only [Submodule.span_eq] using hu
    refine ⟨⟨u,huG⟩,Subtype.ext ?_⟩
    exact hfu.symm
  let e := (LinearEquiv.ofBijective L ⟨hL,hsurj⟩).symm
  refine ⟨e,fun f => ?_⟩
  have hh := (LinearEquiv.ofBijective L ⟨hL,hsurj⟩).apply_symm_apply f
  exact congrArg Subtype.val hh

end IndexTheory
end
