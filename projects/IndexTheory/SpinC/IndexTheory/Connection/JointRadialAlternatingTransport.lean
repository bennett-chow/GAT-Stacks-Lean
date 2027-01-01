import IndexTheory.Connection.RadialAlternatingTransport
import DifferentialGeometry.Geometry.Connection.ParallelTransport.VectorBundle
import DifferentialGeometry.Geometry.Exponential.Trivialization
import DifferentialGeometry.Geometry.Exponential.Intrinsic.Agreement
import DifferentialGeometry.Geometry.Exponential.BranchTrivialization

/-! # Smooth alternating transport in jointly varying radial paths -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Riemannian.Variation
variable {E : Type*} [normE : NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private instance tangentFiberBundle : FiberBundle E (TangentSpace I : M → Type _) :=
  TangentSpace.fiberBundle (I := I) (M := M)

private instance tangentVectorBundle : VectorBundle ℝ E (TangentSpace I : M → Type _) :=
  TangentSpace.vectorBundle (I := I) (M := M)

private instance tangentSmoothVectorBundle :
    ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I := by
  have h : IsManifold I ∞ M := inferInstance
  have : IsManifold I (∞ + 1) M := h
  exact TangentBundle.contMDiffVectorBundle (I := I) (M := M)

private local instance (k : ℕ) : FiniteDimensional ℝ (E [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

private abbrev radialAlternatingConnection (g : SmoothRiemannianMetric I M) (k : ℕ) :=
  (LeviCivita g).alternating k

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private theorem radialAlternatingConnection_smooth
    (g : SmoothRiemannianMetric I M) (k : ℕ) :
    CovariantDerivative.ContMDiffCovariantDerivative (radialAlternatingConnection g k) ∞ :=
  inferInstance

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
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
      (radialAlternatingConnection g k).derivAlongWithin
        (fun t : ℝ => expMap g p (t • v)) Z (Icc 0 1) t = 0)
    (hZ0 : Z 0 = a) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      Z t = radialTransportAlternatingSection g p a (expMap g p (t • v)) := by
  exact (radialAlternatingConnection g k).parallel_section_eq_on_Icc
    (radialAlternatingConnection_smooth g k) (left_mem_Icc.mpr zero_le_one) hγ hZ
    (radialTransportAlternatingSection_mdifferentiableOn_radial g p hv a) hpar
    (fun t ht => radialTransportAlternatingSection_derivAlongWithin_radial g p hv a ht)
    (hZ0.trans (by rw [zero_smul, expMap_zero, radialTransportAlternatingSection_center]))

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private theorem radial_transport_heq
    (g : SmoothRiemannianMetric I M) (p : M) {k : ℕ}
    (a : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) {x y : M} (h : x = y) :
    HEq (radialTransportAlternatingSection g p a x)
      (radialTransportAlternatingSection g p a y) := by
  cases h
  rfl

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem model_norm_symmL_continuous
    (e : Bundle.Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e] (p : M) :
    Continuous (fun v : E => @norm E normE.toNorm (e.symmL ℝ p v)) := by
  change Continuous (fun v : E =>
    ‖tangentSpaceModelContinuousLinearEquiv (I := I) p (e.symmL ℝ p v)‖)
  exact ((tangentSpaceModelContinuousLinearEquiv (I := I) p).continuous.comp
    (e.symmL ℝ p).continuous).norm

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
  [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
private theorem transport_totalSpace_congr (k : ℕ) {p₀ p₁ q₀ q₁ : M}
    (h₀ : p₀ = q₀) (h₁ : p₁ = q₁)
    (T : (TangentSpace I p₀ [⋀^Fin k]→L[ℝ] ℝ) ≃L[ℝ]
      (TangentSpace I p₁ [⋀^Fin k]→L[ℝ] ℝ))
    (f : Bundle.Trivialization (E [⋀^Fin k]→L[ℝ] ℝ)
      (TotalSpace.proj : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
        (fun p : M => TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) → M))
    [MemTrivializationAtlas f] (a : E [⋀^Fin k]→L[ℝ] ℝ) :
    (⟨q₁, T (f.symmL ℝ q₀ a)⟩ : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
      (fun p : M => TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ)) =
      ⟨p₁, T (f.symmL ℝ p₀ a)⟩ := by
  cases h₀
  cases h₁
  rfl

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private theorem model_norm_zero : @norm E normE.toNorm (0 : E) = 0 := norm_zero

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private theorem radial_path_contMDiff
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (e : Bundle.Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e] (U : TopologicalSpace.Opens M)
    (hU : (U : Set M) ⊆ e.baseSet) :
    ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, E))) I ∞
      (fun q : ℝ × (U × E) => expMapIntrinsic g hEnorm (q.2.1 : M)
        (e.symmL ℝ (q.2.1 : M) (q.1 • q.2.2))) := by
  have harg : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, E)))
      (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × (U × E) => ((q.2.1 : M), q.1 • q.2.2)) :=
    (((contMDiff_subtype_val (U := U)).comp (contMDiff_fst.comp contMDiff_snd)).prodMk
      (contMDiff_fst.smul (contMDiff_snd.comp contMDiff_snd)))
  have h := (contMDiffOn_expMapIntrinsic_trivialization g hEnorm e).comp
    (harg.contMDiffOn (s := univ))
    (fun q _ => e.mem_target.mpr (hU q.2.1.property))
  rwa [contMDiffOn_univ] at h

/-- Alternating parallel transport varies smoothly with time, center, initial
velocity and initial form. The entire family uses the actual intrinsic
exponential and induced Levi-Civita connection; no chosen-radius regularity
is needed. -/
theorem exists_smooth_radial_alternating_transport
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (e : Bundle.Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e] (U : TopologicalSpace.Opens M)
    (hU : (U : Set M) ⊆ e.baseSet) (k : ℕ) :
    let γ := fun (t : ℝ) (z : U × E) =>
      expMapIntrinsic g hEnorm (z.1 : M) (e.symmL ℝ (z.1 : M) (t • z.2))
    ∃ T : ∀ t : ℝ, ∀ z : U × E,
        (TangentSpace I (γ 0 z) [⋀^Fin k]→L[ℝ] ℝ) ≃L[ℝ]
          (TangentSpace I (γ t z) [⋀^Fin k]→L[ℝ] ℝ),
      (∀ z, γ 0 z = (z.1 : M)) ∧
      (∀ z, ∀ a : TangentSpace I (γ 0 z) [⋀^Fin k]→L[ℝ] ℝ, T 0 z a = a) ∧
      (∀ (f : Bundle.Trivialization (E [⋀^Fin k]→L[ℝ] ℝ)
          (TotalSpace.proj : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
            (fun p : M => TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) → M)),
        ∀ [MemTrivializationAtlas f],
        ContMDiffOn ((𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, E))).prod
          𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
          (fun q : (ℝ × (U × E)) × (E [⋀^Fin k]→L[ℝ] ℝ) =>
            (⟨γ q.1.1 q.1.2, T q.1.1 q.1.2
              (f.symmL ℝ (γ 0 q.1.2) q.2)⟩ :
                TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
                  (fun p : M => TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ)))
          {q | q.1.1 ∈ Icc (0 : ℝ) 1 ∧ γ 0 q.1.2 ∈ f.baseSet}) ∧
      (∀ (f : Bundle.Trivialization (E [⋀^Fin k]→L[ℝ] ℝ)
          (TotalSpace.proj : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
            (fun p : M => TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) → M)),
        ∀ [MemTrivializationAtlas f],
        ContMDiffOn ((𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, E))).prod
          𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
          (fun q : (ℝ × (U × E)) × (E [⋀^Fin k]→L[ℝ] ℝ) =>
            (⟨γ 0 q.1.2, (T q.1.1 q.1.2).symm
              (f.symmL ℝ (γ q.1.1 q.1.2) q.2)⟩ :
                TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
                  (fun p : M => TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ)))
          {q | q.1.1 ∈ Icc (0 : ℝ) 1 ∧ γ q.1.1 q.1.2 ∈ f.baseSet}) ∧
      (∀ z, ∀ a : TangentSpace I (γ 0 z) [⋀^Fin k]→L[ℝ] ℝ,
        ∀ t ∈ Icc (0 : ℝ) 1,
          (radialAlternatingConnection g k).derivAlongWithin
            (fun s => γ s z) (fun s => T s z a) (Icc (0 : ℝ) 1) t = 0) ∧
      ∀ z, ∀ a : TangentSpace I (γ 0 z) [⋀^Fin k]→L[ℝ] ℝ,
        @norm E normE.toNorm (e.symmL ℝ (z.1 : M) z.2) < radialRadius (I := I) g (z.1 : M) →
        ∀ t ∈ Icc (0 : ℝ) 1,
          T t z a = radialTransportAlternatingSection g (z.1 : M) a (γ t z) := by
  dsimp only
  let γ := fun (t : ℝ) (z : U × E) =>
    expMapIntrinsic g hEnorm (z.1 : M) (e.symmL ℝ (z.1 : M) (t • z.2))
  have hγ := radial_path_contMDiff g hEnorm e U hU
  obtain ⟨T, hT0, hTs, hTi, hTp⟩ :=
    (radialAlternatingConnection g k).exists_parallel_transport_on_Icc
      (IP := I.prod 𝓘(ℝ, E)) (γ := γ) (radialAlternatingConnection_smooth g k)
      (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩) hγ.contMDiffOn
  refine ⟨T, (fun z => by
      simp only [zero_smul, map_zero]
      rw [← expMap_eq_expMapIntrinsic g hEnorm, expMap_zero]),
    hT0, hTs, hTi, hTp, ?_⟩
  intro z a hv t ht
  have heq (s : ℝ) : γ s z =
      expMap g (z.1 : M) (s • e.symmL ℝ (z.1 : M) z.2) := by
    dsimp only [γ]
    rw [map_smul, expMap_eq_expMapIntrinsic g hEnorm]
  have hdiff : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ))
      (fun s => (⟨γ s z, T s z a⟩ : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
        (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ))) (Icc (0 : ℝ) 1) := by
    let f := trivializationAt (E [⋀^Fin k]→L[ℝ] ℝ)
      (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ) (γ 0 z)
    have hf : γ 0 z ∈ f.baseSet := mem_baseSet_trivializationAt _ _ _
    let a0 := f.continuousLinearMapAt ℝ (γ 0 z) a
    have harg : ContMDiff 𝓘(ℝ, ℝ)
        ((𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, E))).prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
        (fun s : ℝ => ((s, z), a0)) :=
      (contMDiff_id.prodMk contMDiff_const).prodMk contMDiff_const
    have h := (hTs f).comp (harg.contMDiffOn (s := Icc 0 1)) (fun _ hs => ⟨hs, hf⟩)
    have h' := h.mdifferentiableOn (by simp)
    simpa only [Function.comp_def, a0, f.symmL_continuousLinearMapAt hf] using h'
  have hcurve : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (fun s : ℝ => γ s z) (Icc 0 1) :=
    (hγ.comp (contMDiff_id.prodMk contMDiff_const)).contMDiffOn.of_le (by simp)
  have h := parallel_radial_eq g (z.1 : M) hv a (fun s => T s z a)
    (by simpa only [heq] using hcurve)
    (by
      apply hdiff.congr
      intro s _
      exact TotalSpace.ext (heq s).symm (heq_of_eq rfl))
    (by
      have hfun : (fun s => γ s z) =
          (fun s => expMap g (z.1 : M) (s • e.symmL ℝ (z.1 : M) z.2)) := funext heq
      rw [← hfun]
      exact hTp z a)
    (hT0 z a) t ht
  exact eq_of_heq ((heq_of_eq h).trans
    (radial_transport_heq g (z.1 : M) a (heq t).symm))

/-- A common inverse exponential branch carries alternating parallel transport
which is smooth jointly in the source, target and initial form. The inverse
transport is smooth as well, and the map agrees with canonical radial
transport wherever the latter's fixed-center radial ball applies. -/
theorem exists_smooth_alternating_transport_on_diagonal_branch
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g) (c : M)
    (B : DiagonalInverseBranch g hEnorm c)
    (e : Bundle.Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e] (hc : c ∈ e.baseSet) (k : ℕ) :
    ∃ W : TopologicalSpace.Opens (M × M), (c, c) ∈ W ∧ (W : Set (M × M)) ⊆ B.dom ∧
      ∃ P : ∀ z : W, (TangentSpace I z.val.1 [⋀^Fin k]→L[ℝ] ℝ) ≃L[ℝ]
          (TangentSpace I z.val.2 [⋀^Fin k]→L[ℝ] ℝ),
        (∀ (f : Bundle.Trivialization (E [⋀^Fin k]→L[ℝ] ℝ)
            (TotalSpace.proj : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
              (fun p : M => TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) → M)),
          ∀ [MemTrivializationAtlas f],
          ContMDiffOn ((I.prod I).prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ))
            (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
            (fun q : W × (E [⋀^Fin k]→L[ℝ] ℝ) =>
              (⟨q.1.val.2, P q.1 (f.symmL ℝ q.1.val.1 q.2)⟩ :
                TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
                  (fun p : M => TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ)))
            {q | q.1.val.1 ∈ f.baseSet}) ∧
        (∀ (f : Bundle.Trivialization (E [⋀^Fin k]→L[ℝ] ℝ)
            (TotalSpace.proj : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
              (fun p : M => TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) → M)),
          ∀ [MemTrivializationAtlas f],
          ContMDiffOn ((I.prod I).prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ))
            (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
            (fun q : W × (E [⋀^Fin k]→L[ℝ] ℝ) =>
              (⟨q.1.val.1, (P q.1).symm (f.symmL ℝ q.1.val.2 q.2)⟩ :
                TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
                  (fun p : M => TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ)))
            {q | q.1.val.2 ∈ f.baseSet}) ∧
        (∀ z : W, ∀ a : TangentSpace I z.val.1 [⋀^Fin k]→L[ℝ] ℝ,
          @norm E normE.toNorm (e.symmL ℝ z.val.1 (e (B.inv z.val)).2) <
            radialRadius (I := I) g z.val.1 →
          P z a = radialTransportAlternatingSection g z.val.1 a z.val.2) ∧
        (∀ p : M, (p, p) ∈ W → ∀ᶠ q in 𝓝 p,
          ∃ hq : (p, q) ∈ W, ∀ a : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ,
            P ⟨(p, q), hq⟩ a = radialTransportAlternatingSection g p a q) ∧
        let δ := fun (t : ℝ) (z : W) => expMapIntrinsic g hEnorm z.val.1
          (e.symmL ℝ z.val.1 (t • (e (B.inv z.val)).2))
        ∃ Q : ∀ t : ℝ, ∀ z : W,
            (TangentSpace I z.val.1 [⋀^Fin k]→L[ℝ] ℝ) ≃L[ℝ]
              (TangentSpace I (δ t z) [⋀^Fin k]→L[ℝ] ℝ),
          (∀ z : W, δ 0 z = z.val.1 ∧ δ 1 z = z.val.2) ∧
          (∀ z : W, ∀ t ∈ Icc (0 : ℝ) 1,
            (z.val.1, δ t z) ∈ W ∧
              (e (B.inv (z.val.1, δ t z))).2 = t • (e (B.inv z.val)).2) ∧
          (∀ z : W, ∀ a : TangentSpace I z.val.1 [⋀^Fin k]→L[ℝ] ℝ, Q 0 z a = a) ∧
          (∀ z : W, ∀ a : TangentSpace I z.val.1 [⋀^Fin k]→L[ℝ] ℝ, Q 1 z a = P z a) ∧
          (∀ z : W, ∀ a : TangentSpace I z.val.1 [⋀^Fin k]→L[ℝ] ℝ,
            MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ))
              (fun t => (⟨δ t z, Q t z a⟩ : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
                (fun p : M => TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ))) (Icc (0 : ℝ) 1)) ∧
          ∀ z : W, ∀ a : TangentSpace I z.val.1 [⋀^Fin k]→L[ℝ] ℝ, ∀ t ∈ Icc (0 : ℝ) 1,
            (radialAlternatingConnection g k).derivAlongWithin
              (fun s => δ s z) (fun s => Q s z a) (Icc (0 : ℝ) 1) t = 0 := by
  obtain ⟨S, hS, hcS, r, hr, V, hV, hcV, hVB, hSe, _, _, hF, hR, hFV, hRV, hleft, hright⟩ :=
    B.exists_ball_trivialization_domain e hc isOpen_univ (mem_univ (c, (0 : E)))
  let U : TopologicalSpace.Opens M := ⟨S, hS⟩
  let W : TopologicalSpace.Opens (M × M) := ⟨V, hV⟩
  have hU : (U : Set M) ⊆ e.baseSet := by
    intro p hp
    have ht : (p, (0 : E)) ∈ S ×ˢ Metric.ball (0 : E) r :=
      ⟨hp, Metric.mem_ball_self hr⟩
    exact e.mem_target.mp (hSe ht).2
  obtain ⟨T, hTbase, hT0, hTs, hTi, hTp, hTrad⟩ :=
    exists_smooth_radial_alternating_transport g hEnorm e U hU k
  let R : W → U × E := fun z => ⟨⟨z.val.1, (hRV z.property).1⟩, (e (B.inv z.val)).2⟩
  have hRs : ContMDiff (I.prod I) (I.prod 𝓘(ℝ, E)) ∞ R := by
    have hsub : ContMDiff (I.prod I) (I.prod 𝓘(ℝ, E)) ∞
        (fun z : W => (z.val.1, (e (B.inv z.val)).2)) :=
      hR.comp_contMDiff contMDiff_subtype_val (fun z => z.property)
    have hfst : ContMDiff (I.prod I) I ∞ (fun z : W => (R z).1) := by
      apply (ContMDiff.subtypeVal_comp_iff U _).mp
      exact contMDiff_fst.comp contMDiff_subtype_val
    have hsnd := contMDiff_snd.comp hsub
    exact hfst.prodMk hsnd
  let γ := fun (t : ℝ) (z : U × E) =>
    expMapIntrinsic g hEnorm (z.1 : M) (e.symmL ℝ (z.1 : M) (t • z.2))
  have hb0 (z : W) : γ 0 (R z) = z.val.1 := hTbase (R z)
  have hb1 (z : W) : γ 1 (R z) = z.val.2 := by
    have h := congrArg Prod.snd (hright z.property)
    simpa only [γ, R, one_smul] using h
  let P : ∀ z : W, (TangentSpace I z.val.1 [⋀^Fin k]→L[ℝ] ℝ) ≃L[ℝ]
      (TangentSpace I z.val.2 [⋀^Fin k]→L[ℝ] ℝ) := fun z => T 1 (R z)
  have hagree (z : W) (a : TangentSpace I z.val.1 [⋀^Fin k]→L[ℝ] ℝ)
      (hv : @norm E normE.toNorm (e.symmL ℝ z.val.1 (e (B.inv z.val)).2) <
        radialRadius (I := I) g z.val.1) :
      P z a = radialTransportAlternatingSection g z.val.1 a z.val.2 := by
    have h := hTrad (R z) a hv 1 (right_mem_Icc.mpr zero_le_one)
    exact eq_of_heq ((heq_of_eq h).trans (radial_transport_heq g z.val.1 a (hb1 z)))
  refine ⟨W, hcV, hVB, P, ?_, ?_, hagree, ?_, ?_⟩
  · intro f _
    have harg : ContMDiff ((I.prod I).prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ))
        ((𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, E))).prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
        (fun q : W × (E [⋀^Fin k]→L[ℝ] ℝ) => (((1 : ℝ), R q.1), q.2)) :=
      (contMDiff_const.prodMk (hRs.comp contMDiff_fst)).prodMk contMDiff_snd
    have h := (hTs f).comp
      (harg.contMDiffOn (s := {q : W × (E [⋀^Fin k]→L[ℝ] ℝ) | q.1.val.1 ∈ f.baseSet}))
      (fun q hq => ⟨right_mem_Icc.mpr zero_le_one, by
        change γ 0 (R q.1) ∈ f.baseSet
        rw [hb0]
        exact hq⟩)
    apply h.congr
    intro q _
    exact transport_totalSpace_congr k (hb0 q.1) (hb1 q.1) (T 1 (R q.1)) f q.2
  · intro f _
    have harg : ContMDiff ((I.prod I).prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ))
        ((𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, E))).prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
        (fun q : W × (E [⋀^Fin k]→L[ℝ] ℝ) => (((1 : ℝ), R q.1), q.2)) :=
      (contMDiff_const.prodMk (hRs.comp contMDiff_fst)).prodMk contMDiff_snd
    have h := (hTi f).comp
      (harg.contMDiffOn (s := {q : W × (E [⋀^Fin k]→L[ℝ] ℝ) | q.1.val.2 ∈ f.baseSet}))
      (fun q hq => ⟨right_mem_Icc.mpr zero_le_one, by
        change γ 1 (R q.1) ∈ f.baseSet
        rw [hb1]
        exact hq⟩)
    apply h.congr
    intro q _
    exact transport_totalSpace_congr k (hb1 q.1) (hb0 q.1) (T 1 (R q.1)).symm f q.2
  · intro p hp
    have hpS : p ∈ S := (hRV hp).1
    have hz : (e (B.inv (p, p))).2 = 0 := by
      have ht : (p, (0 : E)) ∈ S ×ˢ Metric.ball (0 : E) r :=
        ⟨hpS, Metric.mem_ball_self hr⟩
      have h := congrArg Prod.snd (hleft ht)
      dsimp only at h
      rw [map_zero, ← expMap_eq_expMapIntrinsic g hEnorm, expMap_zero] at h
      exact h
    have hpair : Continuous (fun q : M => (p, q)) := continuous_const.prodMk continuous_id
    have hcoord : ContinuousAt (fun q : M => (e (B.inv (p, q))).2) p := by
      have h := (hR.continuousOn.continuousAt (hV.mem_nhds hp)).comp hpair.continuousAt
      have h' := continuous_snd.continuousAt.comp h
      exact h'
    have hn := (model_norm_symmL_continuous e p).continuousAt.comp hcoord
    have hsmall : ∀ᶠ q in 𝓝 p,
        @norm E normE.toNorm (e.symmL ℝ p (e (B.inv (p, q))).2) < radialRadius (I := I) g p :=
      hn.eventually_lt continuousAt_const (by
        simp only [Function.comp_def, hz, map_zero]
        change @norm E normE.toNorm (0 : E) < radialRadius (I := I) g p
        rw [model_norm_zero]
        exact radialRadius_pos g p)
    have hnear : ∀ᶠ q in 𝓝 p, (p, q) ∈ W :=
      hpair.continuousAt.eventually (hV.mem_nhds hp)
    filter_upwards [hnear, hsmall] with q hq hs
    exact ⟨hq, fun a => hagree ⟨(p, q), hq⟩ a hs⟩

  · have hrad (z : W) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        (z.val.1, γ t (R z)) ∈ W ∧
          (e (B.inv (z.val.1, γ t (R z)))).2 = t • (e (B.inv z.val)).2 := by
      have hv := hRV z.property
      have hball : t • (e (B.inv z.val)).2 ∈ Metric.ball (0 : E) r := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt
          (by simpa only [Metric.mem_ball, dist_zero_right] using hv.2)
      have hscaled : (z.val.1, t • (e (B.inv z.val)).2) ∈ S ×ˢ Metric.ball (0 : E) r :=
        ⟨hv.1, hball⟩
      exact ⟨hFV hscaled, congrArg Prod.snd (hleft hscaled)⟩
    refine ⟨fun t z => T t (R z), (fun z => ⟨hb0 z, hb1 z⟩), hrad,
      (fun z a => hT0 (R z) a), (fun _ _ => rfl), ?_, (fun z a => hTp (R z) a)⟩
    intro z a
    let f := trivializationAt (E [⋀^Fin k]→L[ℝ] ℝ)
      (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ) (γ 0 (R z))
    have hf : γ 0 (R z) ∈ f.baseSet := mem_baseSet_trivializationAt _ _ _
    let a0 := f.continuousLinearMapAt ℝ (γ 0 (R z)) a
    have harg : ContMDiff 𝓘(ℝ, ℝ)
        ((𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, E))).prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
        (fun s : ℝ => ((s, R z), a0)) :=
      (contMDiff_id.prodMk contMDiff_const).prodMk contMDiff_const
    have h := (hTs f).comp (harg.contMDiffOn (s := Icc 0 1)) (fun _ hs => ⟨hs, hf⟩)
    have h' := h.mdifferentiableOn (by simp)
    have ha : f.symmL ℝ (γ 0 (R z)) a0 = a := f.symmL_continuousLinearMapAt hf a
    apply h'.congr
    intro t _
    change (⟨γ t (R z), T t (R z) a⟩ : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
      (fun p : M => TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ)) =
        ⟨γ t (R z), T t (R z) (f.symmL ℝ (γ 0 (R z)) a0)⟩
    rw [ha]

end DifferentialGeometry.Geometry.Riemannian.Variation
end
