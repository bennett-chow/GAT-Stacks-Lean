import Continuation.SignatureJointGeometry.All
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

private theorem parallel_radial_eq
    (g : SmoothRiemannianMetric I M) (p : M)
    {v : TangentSpace I p} (hv : ‖(v : E)‖ < radialRadius (I := I) g p)
    {k : ℕ} (a : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ)
    (Z : ∀ t : ℝ, TangentSpace I (expMap g p (t • v)) [⋀^Fin k]→L[ℝ] ℝ)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (fun t : ℝ => expMap g p (t • v)) (Icc 0 1))
    (hZ : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ))
      (fun t => (⟨expMap g p (t • v), Z t⟩ :
        TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
          (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ))) (Icc 0 1))
    (hpar : ∀ t ∈ Icc (0 : ℝ) 1,
      ((LeviCivita g).alternating k).derivAlongWithin
        (fun t : ℝ => expMap g p (t • v)) Z (Icc 0 1) t = 0)
    (hZ0 : Z 0 = a) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      Z t = radialTransportAlternatingSection g p a (expMap g p (t • v)) := by
  exact ((LeviCivita g).alternating k).parallel_section_eq_on_Icc
    inferInstance (left_mem_Icc.mpr zero_le_one) hγ hZ
    (radialTransportAlternatingSection_mdifferentiableOn_radial g p hv a) hpar
    (fun t ht => radialTransportAlternatingSection_derivAlongWithin_radial g p hv a ht)
    (hZ0.trans (by rw [zero_smul, expMap_zero, radialTransportAlternatingSection_center]))

/-- A jointly smooth fundamental family for the induced alternating connection agrees with
unchanged original radial transport wherever the original fixed-center radial ball applies.
The parameter neighborhood and the parallel family are produced from the metric and charts. -/
theorem exists_joint_radial_alternating_fundamental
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
        ∀ p ∈ Ω, ∀ a : TangentSpace I (κ.symm p.1) [⋀^Fin k]→L[ℝ] ℝ,
          ‖(e.symmL ℝ (κ.symm p.1) p.2 : E)‖ < radialRadius (I := I) g (κ.symm p.1) →
          ∀ t ∈ Icc (0 : ℝ) 1,
            f.symmL ℝ (γ p t) (Φ p t (f.continuousLinearMapAt ℝ (κ.symm p.1) a)) =
              radialTransportAlternatingSection g (κ.symm p.1) a (γ p t) := by
  dsimp only
  let κ := extChartAt I c
  let γ : (E × E) → ℝ → M := fun p t =>
    expMap g (κ.symm p.1) (e.symmL ℝ (κ.symm p.1) (t • p.2))
  obtain ⟨Ω, hΩ, hcΩ, hbase, hzero, hγ, hcover, Φ, hΦ, hinit, hinv, hinvs, hlift, hpar⟩ :=
    ((LeviCivita g).alternating k).exists_expMap_radial_parallel_fundamental
      inferInstance g e f hc hcf
  refine ⟨Ω, hΩ, hcΩ, hbase, hzero, hγ, hcover, Φ,
    hΦ, hinit, hinv, hinvs, hlift, hpar, ?_⟩
  intro p hp a hv t ht
  let p₀ := κ.symm p.1
  let v : TangentSpace I p₀ := e.symmL ℝ p₀ p.2
  let a₀ := f.continuousLinearMapAt ℝ p₀ a
  have heq (s : ℝ) : γ p s = expMap g p₀ (s • v) := by
    dsimp only [γ, p₀, v]
    rw [map_smul]
  have hsub : Icc (0 : ℝ) 1 ⊆ Ioo (-1 : ℝ) 2 := by
    intro s hs
    constructor <;> linarith [hs.1, hs.2]
  have hpath : ContDiff ℝ ∞ (fun s : ℝ => ((p, s), a₀)) :=
    (contDiff_const.prodMk contDiff_id).prodMk contDiff_const
  have hZ := (hlift.comp hpath.contMDiff.contMDiffOn
    (fun _ hs => ⟨⟨hp, hs⟩, mem_univ a₀⟩)).mdifferentiableOn (by simp)
  have hcurve : ContMDiffOn 𝓘(ℝ) I 1 (γ p) (Icc (0 : ℝ) 1) :=
    ((hγ.comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
      (fun _ hs => ⟨hp, hs⟩)).mono hsub).of_le (by simp)
  have hp₀ : p₀ ∈ f.baseSet := by
    have h := (hcover p hp 0 (by constructor <;> norm_num)).1
    rwa [hzero] at h
  have hZ₀ : f.symmL ℝ (γ p 0) (Φ p 0 a₀) = a := by
    rw [hinit p hp, ContinuousLinearMap.id_apply]
    erw [show γ p 0 = p₀ from hzero p]
    exact f.symmL_continuousLinearMapAt hp₀ a
  have hparallel : ∀ s ∈ Icc (0 : ℝ) 1,
      ((LeviCivita g).alternating k).derivAlongWithin (γ p)
        (fun r => f.symmL ℝ (γ p r) (Φ p r a₀)) (Icc (0 : ℝ) 1) s = 0 := by
    intro s hs
    exact ((LeviCivita g).alternating k).derivAlongWithin_eq_zero_mono
      (hZ s (hsub hs)) hsub (hpar p hp a₀ s (hsub hs))
  have hfun : γ p = fun s => expMap g p₀ (s • v) := funext heq
  have hdiff : MDifferentiableOn 𝓘(ℝ) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ))
      (fun s => (⟨γ p s, f.symmL ℝ (γ p s) (Φ p s a₀)⟩ :
        TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
          (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ))) (Icc (0 : ℝ) 1) :=
    hZ.mono hsub
  rw [hfun] at hcurve hparallel hdiff hZ₀
  have h := parallel_radial_eq g p₀ hv a
    (fun s => f.symmL ℝ (expMap g p₀ (s • v)) (Φ p s a₀)) hcurve hdiff hparallel hZ₀ t ht
  rw [← heq t] at h
  exact h

end DifferentialGeometry.Geometry.Riemannian.Variation
