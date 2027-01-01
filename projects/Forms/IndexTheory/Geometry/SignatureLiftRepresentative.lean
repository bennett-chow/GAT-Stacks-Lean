import IndexTheory.Geometry.SignatureInteriorSeparation
import IndexTheory.Geometry.ClosedSignatureGraphRepresentative
import IndexTheory.Geometry.SignatureTuplePullback
import DifferentialGeometry.Topology.Manifold.OpenTarget

/-! # Uniqueness of the physical ambient representative on the compact domain -/
noncomputable section
open Set Bundle Manifold DifferentialGeometry TopologicalSpace
open scoped Manifold ContDiff Topology BoundedContinuousFunction
namespace IndexTheory
variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M]
  (W : Whitney.Data (EuclideanSpace ℝ (Fin 4)) M) (K : Set M) [CompactSpace K]
  (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)
local notation "FormsM" => DifferentialForm (𝓡 4) M 0 × DifferentialForm (𝓡 4) M 1 ×
  DifferentialForm (𝓡 4) M 2 × DifferentialForm (𝓡 4) M 3 × DifferentialForm (𝓡 4) M 4


variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) N]
  [IsManifold (𝓡 4) ∞ N]

omit [T2Space M] in
/-- The actual pulled-back values of a harmonic reconstruction determine its entire ambient
Whitney representative on a regular closed domain. -/
theorem formRestriction4_eq_of_lifted_reconstruction
    (A : Submodule ℝ FormsM) {u v : K →ᵇ Whitney.FormFibre4 W.n}
    (huv : (u,v) ∈ (A.map (squaredSignatureGraph W K g o)).topologicalClosure)
    (hK : K ⊆ closure (_root_.interior K))
    (F : N ≃ₘ⟮𝓡 4,𝓡 4⟯ (⟨_root_.interior K,isOpen_interior⟩ : Opens M))
    (f : DifferentialForm (𝓡 4) N 0 × DifferentialForm (𝓡 4) N 1 ×
      DifferentialForm (𝓡 4) N 2 × DifferentialForm (𝓡 4) N 3 × DifferentialForm (𝓡 4) N 4)
    (hf : ∀ x : N, let L := mfderiv (𝓡 4) (𝓡 4) F x
      let a := u ⟨F x,interior_subset (F x).property⟩
      f.1 x = (W.ρ 0 (F x : M) (Whitney.FormFibre4.pr₀ a)).compContinuousLinearMap L ∧
      f.2.1 x = (W.ρ 1 (F x : M) (Whitney.FormFibre4.pr₁ a)).compContinuousLinearMap L ∧
      f.2.2.1 x = (W.ρ 2 (F x : M) (Whitney.FormFibre4.pr₂ a)).compContinuousLinearMap L ∧
      f.2.2.2.1 x = (W.ρ 3 (F x : M) (Whitney.FormFibre4.pr₃ a)).compContinuousLinearMap L ∧
      f.2.2.2.2 x = (W.ρ 4 (F x : M) (Collar.fibrePr₄ a)).compContinuousLinearMap L)
    (γ : FormsM)
    (hγ : pullbackT (fun x : N => (F x : M)) (contMDiff_subtype_val.comp F.contMDiff) γ = f) :
    W.formRestriction4 K γ = u := by
  let Ω : Opens M := ⟨_root_.interior K,isOpen_interior⟩
  let φ : N → M := fun x => F x
  have hinj (y : N) {k : ℕ} (a b : EuclideanSpace ℝ (Fin 4) [⋀^Fin k]→L[ℝ] ℝ)
      (he : a.compContinuousLinearMap (mfderiv (𝓡 4) (𝓡 4) F y) =
        b.compContinuousLinearMap (mfderiv (𝓡 4) (𝓡 4) F y)) : a = b := by
    let L := (F.isLocalDiffeomorph y).mfderivToContinuousLinearEquiv (by simp)
    apply ContinuousAlternatingMap.ext
    intro w
    have hh := congrArg (fun q => q (fun i => L.symm (w i))) he
    change a (fun i => L (L.symm (w i))) = b (fun i => L (L.symm (w i))) at hh
    have hL : (fun i => L (L.symm (w i))) = w := funext fun i => L.apply_symm_apply (w i)
    rw [hL] at hh
    exact hh
  apply formRestriction4_eq_of_reconstructsOnInterior W K g o A huv hK γ
  intro x
  let y := F.symm x
  have hy : F y = x := F.apply_symm_apply x
  have hd : mfderiv (𝓡 4) (𝓡 4) φ y = mfderiv (𝓡 4) (𝓡 4) F y :=
    DifferentialGeometry.Topology.mfderiv_subtypeVal_comp Ω F y
  have hv := hf y
  have hg0 := congrArg (fun a => a.1 y) hγ
  have hg1 := congrArg (fun a => a.2.1 y) hγ
  have hg2 := congrArg (fun a => a.2.2.1 y) hγ
  have hg3 := congrArg (fun a => a.2.2.2.1 y) hγ
  have hg4 := congrArg (fun a => a.2.2.2.2 y) hγ
  change (γ.1 (φ y)).compContinuousLinearMap (mfderiv (𝓡 4) (𝓡 4) φ y) = f.1 y at hg0
  change (γ.2.1 (φ y)).compContinuousLinearMap (mfderiv (𝓡 4) (𝓡 4) φ y) = f.2.1 y at hg1
  change (γ.2.2.1 (φ y)).compContinuousLinearMap (mfderiv (𝓡 4) (𝓡 4) φ y) = f.2.2.1 y at hg2
  change (γ.2.2.2.1 (φ y)).compContinuousLinearMap (mfderiv (𝓡 4) (𝓡 4) φ y) = f.2.2.2.1 y at hg3
  change (γ.2.2.2.2 (φ y)).compContinuousLinearMap (mfderiv (𝓡 4) (𝓡 4) φ y) = f.2.2.2.2 y at hg4
  rw [hd] at hg0 hg1 hg2 hg3 hg4
  have hz0 := hinj y _ _ (hg0.trans hv.1)
  have hz1 := hinj y _ _ (hg1.trans hv.2.1)
  have hz2 := hinj y _ _ (hg2.trans hv.2.2.1)
  have hz3 := hinj y _ _ (hg3.trans hv.2.2.2.1)
  have hz4 := hinj y _ _ (hg4.trans hv.2.2.2.2)
  have hxy : (F y : M) = (x : M) := congrArg Subtype.val hy
  have heq (k : ℕ) (a : DifferentialForm (𝓡 4) M k) :
      (a (x : M) : EuclideanSpace ℝ (Fin 4) [⋀^Fin k]→L[ℝ] ℝ) = a (φ y) := by
    let af : M → EuclideanSpace ℝ (Fin 4) [⋀^Fin k]→L[ℝ] ℝ := fun z => a z
    have hh : af (F y) = af x := congrArg af hxy
    exact hh.symm
  exact ⟨by simpa only [hy] using (heq 0 γ.1).trans hz0,
    by simpa only [hy] using (heq 1 γ.2.1).trans hz1,
    by simpa only [hy] using (heq 2 γ.2.2.1).trans hz2,
    by simpa only [hy] using (heq 3 γ.2.2.2.1).trans hz3,
    by simpa only [hy] using (heq 4 γ.2.2.2.2).trans hz4⟩

end IndexTheory
end
