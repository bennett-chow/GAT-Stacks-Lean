import Continuation.SignatureJointRescaling.Rescaling
import Continuation.SignatureJointTransport.Fundamental
import Continuation.SignatureRadialRecursion.RadialAlong
import Continuation.SignatureParallelExistence.Uniqueness

/-! Joint center regularity with exact agreement with the original radial alternating section. -/
noncomputable section
open Bundle Manifold Set Function DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.Variation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x
private local instance (k : ℕ) : FiniteDimensional ℝ (E [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

/-- A jointly smooth fundamental family for the induced alternating connection agrees with
unchanged original radial transport wherever the original fixed-center radial ball applies.
The same family satisfies radial rescaling on its entire common parameter domain. -/
theorem exists_joint_radial_alternating_fundamental_rescaling
    (g : SmoothRiemannianMetric I M)
    (e : Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e]
    (k : ℕ)
    (f : Trivialization (E [⋀^Fin k]→L[ℝ] ℝ)
      (π (E [⋀^Fin k]→L[ℝ] ℝ) (fun x : M => TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)))
    [MemTrivializationAtlas f]
    {c : M} (hc : c ∈ e.baseSet) (hcf : c ∈ f.baseSet) :
    let κ := extChartAt I c
    let γ : (E × E) → ℝ → M := fun p t =>
      expMap g (κ.symm p.1) (e.symmL ℝ (κ.symm p.1) (t • p.2))
    ∃ Ω : Set (E × E), IsOpen Ω ∧ (κ c, 0) ∈ Ω ∧
      (∀ p ∈ Ω, p.1 ∈ κ.target ∧ κ.symm p.1 ∈ e.baseSet) ∧
      (∀ p, γ p 0 = κ.symm p.1) ∧
      ContMDiffOn 𝓘(ℝ, (E × E) × ℝ) I ∞ (uncurry γ) (Ω ×ˢ Ioo (-1 : ℝ) 2) ∧
      (∀ p ∈ Ω, ∀ t ∈ Icc (-1 : ℝ) 2,
        γ p t ∈ f.baseSet ∧ e.symmL ℝ (κ.symm p.1) (t • p.2) ∈ expDomain g (κ.symm p.1)) ∧
      ∃ Φ : (E × E) → ℝ → (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ),
        ContDiffOn ℝ ∞ (uncurry Φ) (Ω ×ˢ Ioo (-1 : ℝ) 2) ∧
        (∀ p ∈ Ω, Φ p 0 = ContinuousLinearMap.id ℝ (E [⋀^Fin k]→L[ℝ] ℝ)) ∧
        (∀ p ∈ Ω, ∀ t ∈ Ioo (-1 : ℝ) 2, (Φ p t).IsInvertible) ∧
        ContDiffOn ℝ ∞ (fun q : (E × E) × ℝ => (Φ q.1 q.2).inverse)
          (Ω ×ˢ Ioo (-1 : ℝ) 2) ∧
        ContMDiffOn 𝓘(ℝ, ((E × E) × ℝ) × (E [⋀^Fin k]→L[ℝ] ℝ))
          (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
          (fun q => (⟨γ q.1.1 q.1.2, f.symmL ℝ (γ q.1.1 q.1.2)
            (Φ q.1.1 q.1.2 q.2)⟩ : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
              (fun x : M => TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)))
          ((Ω ×ˢ Ioo (-1 : ℝ) 2) ×ˢ univ) ∧
        (∀ p ∈ Ω, ∀ v : (E [⋀^Fin k]→L[ℝ] ℝ), ∀ t ∈ Ioo (-1 : ℝ) 2,
          ((LeviCivita g).alternating k).derivAlongWithin (γ p)
            (fun s => f.symmL ℝ (γ p s) (Φ p s v)) (Ioo (-1 : ℝ) 2) t = 0) ∧
        (∀ p ∈ Ω, ∀ a : TangentSpace I (κ.symm p.1) [⋀^Fin k]→L[ℝ] ℝ,
          ‖(e.symmL ℝ (κ.symm p.1) p.2 : E)‖ < radialRadius (I := I) g (κ.symm p.1) →
          ∀ t ∈ Icc (0 : ℝ) 1,
            f.symmL ℝ (γ p t) (Φ p t (f.continuousLinearMapAt ℝ (κ.symm p.1) a)) =
              radialTransportAlternatingSection g (κ.symm p.1) a (γ p t)) ∧
        ∀ p ∈ Ω, ∀ τ ∈ Icc (0 : ℝ) 1, (p.1, τ • p.2) ∈ Ω →
          ∀ t ∈ Icc (0 : ℝ) 1, Φ (p.1, τ • p.2) t = Φ p (τ * t) := by
  dsimp only
  let κ := extChartAt I c
  let γ : (E × E) → ℝ → M := fun p t =>
    expMap g (κ.symm p.1) (e.symmL ℝ (κ.symm p.1) (t • p.2))
  obtain ⟨Ω, hΩ, hcΩ, hbase, hzero, hγ, hcover, Φ, hΦ, hinit, hinv, hinvs,
    hlift, hpar, hagree⟩ := exists_joint_radial_alternating_fundamental g e k f hc hcf
  have hsub : Icc (0 : ℝ) 1 ⊆ Ioo (-1 : ℝ) 2 := by
    intro s hs
    constructor <;> linarith [hs.1, hs.2]
  have hcurve (p : E × E) (hp : p ∈ Ω) :
      ContMDiffOn 𝓘(ℝ) I 1 (γ p) (Icc (0 : ℝ) 1) :=
    ((hγ.comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
      (fun _ hs => ⟨hp, hs⟩)).mono hsub).of_le (by simp)
  have hdiff (p : E × E) (hp : p ∈ Ω) (a : E [⋀^Fin k]→L[ℝ] ℝ) :
      MDifferentiableOn 𝓘(ℝ) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ))
        (fun t => (⟨γ p t, f.symmL ℝ (γ p t) (Φ p t a)⟩ :
          TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
            (fun x : M => TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ))) (Ioo (-1 : ℝ) 2) :=
    (hlift.comp ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const).contMDiff.contMDiffOn
      (fun _ hs => ⟨⟨hp, hs⟩, mem_univ a⟩)).mdifferentiableOn (by simp)
  have hparallel (p : E × E) (hp : p ∈ Ω) (a : E [⋀^Fin k]→L[ℝ] ℝ)
      (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ((LeviCivita g).alternating k).derivAlongWithin (γ p)
        (fun s => f.symmL ℝ (γ p s) (Φ p s a)) (Icc (0 : ℝ) 1) t = 0 :=
    ((LeviCivita g).alternating k).derivAlongWithin_eq_zero_mono
      (hdiff p hp a t (hsub ht)) hsub (hpar p hp a t (hsub ht))
  refine ⟨Ω, hΩ, hcΩ, hbase, hzero, hγ, hcover, Φ, hΦ, hinit, hinv, hinvs,
    hlift, hpar, hagree, ?_⟩
  intro p hp τ hτ hpτ t ht
  exact ((LeviCivita g).alternating k).expMap_parallel_fundamental_rescale inferInstance
    g e f κ.symm hinit hcurve (fun q hq a => (hdiff q hq a).mono hsub) hparallel
    (fun q hq s hs => (hcover q hq s (Ioo_subset_Icc_self (hsub hs))).1) hp hτ hpτ ht

end DifferentialGeometry.Geometry.Riemannian.Variation
