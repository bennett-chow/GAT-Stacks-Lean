import IndexTheory.Analysis.OddSignatureC1Jets3
import IndexTheory.Analysis.OddSignatureLeadingCoefficient3

/-!
# `c₁ = 0` for the odd signature heat trace in dimension three (assembly)

`d⋆` at a point in `⋆`-coordinates, and the vanishing of the trace
`Σ_c ⋆((d⋆β_c)(p))_c` for global two-forms `β_c` with the germs of `U₁(⋆eᶜ)` at `p`, given the
structural decomposition of `a ↦ ∇(tr ∇² U₀ a)(p)`.
-/

noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff BigOperators Topology

namespace IndexTheory
open IndexTheory.HeatTraceC1


section FrameDStar
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

omit [T2Space M] [I.Boundaryless] in
/-- In a basis with `vol(b₀, b₁, b₂) = 1` the metric volume form is the Levi-Civita symbol. -/
theorem metricVolumeFormAt_basis_eq_eps3 (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (p : M) (b : Module.Basis (Fin 3) ℝ (TangentSpace I p))
    (hvol : metricVolumeFormAt g o p ![b 0, b 1, b 2] = 1) (i j k : Fin 3) :
    metricVolumeFormAt g o p ![b i, b j, b k] = eps3 i j k := by
  have h := (metricVolumeFormAt g o p).toAlternatingMap.eq_smul_basis_det b
  have hb : (⇑b : Fin 3 → TangentSpace I p) = ![b 0, b 1, b 2] := by
    funext r; fin_cases r <;> rfl
  have hv := congrArg (fun f : TangentSpace I p [⋀^Fin 3]→ₗ[ℝ] ℝ => f ![b i, b j, b k]) h
  simp only [AlternatingMap.smul_apply, smul_eq_mul] at hv
  change metricVolumeFormAt g o p ![b i, b j, b k] =
    metricVolumeFormAt g o p ⇑b * b.det ![b i, b j, b k] at hv
  rw [hv, hb, hvol, one_mul, Module.Basis.det_apply, Matrix.det_fin_three]
  simp only [Module.Basis.toMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [eps3] <;> norm_num

/-- **`d⋆` at a point in `⋆`-coordinates:** `⋆(d⋆β)(p)_c = Σ_{k,e} ε_{kec} ⋆(∇_{b_k} β)(p)_e`. -/
theorem starCoord_dStar3 (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (p : M) (b : Module.Basis (Fin 3) ℝ (TangentSpace I p))
    (hON : ∀ i j, g.inner p (b i) (b j) = if i = j then 1 else 0)
    (hvol : metricVolumeFormAt g o p ![b 0, b 1, b 2] = 1)
    (β : DifferentialForm I M 2) (c : Fin 3) :
    starCoord b (Analysis.dStar3 g o β p) c =
      ∑ k, ∑ e, eps3 k e c *
        starCoord b ((LeviCivita g).alternating 2 (fun y => β y) p (b k)) e := by
  have hd : ∀ u v : TangentSpace I p, Analysis.dStar3 g o β p ![u, v] =
      (LeviCivita g).alternating 1 (fun y => metricHodgeStar3Two g o β y) p u ![v] -
        (LeviCivita g).alternating 1 (fun y => metricHodgeStar3Two g o β y) p v ![u] := by
    intro u v
    rw [Analysis.dStar3_apply]
    exact DifferentialForm.exteriorDerivative_one_eq_leviCivita g _ p u v
  have hs : ∀ (X : TangentSpace I p) (l : Fin 3),
      (LeviCivita g).alternating 1 (fun y => metricHodgeStar3Two g o β y) p X ![b l] =
        (1 / 2 : ℝ) * ∑ j, ∑ i, eps3 i j l *
          ∑ e, eps3 i j e * starCoord b ((LeviCivita g).alternating 2 (fun y => β y) p X) e := by
    intro X l
    rw [metricHodgeStar3Two_covariantDerivative_apply_orthonormal g o β p b hON X ![b l]]
    simp only [Matrix.cons_val_zero, metricVolumeFormAt_basis_eq_eps3 g o p b hvol,
      apply_eq_sum_eps3_starCoord (⇑b)]
  simp only [starCoord] at hs ⊢
  simp only [hd, hs]
  simp only [Fin.sum_univ_three, eps3]
  norm_num
  ring

end FrameDStar

section C1Assembly
open DifferentialGeometry.Geometry.Curvature Matrix ContinuousAlternatingMap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [IsManifold I ∞ M] [T2Space M] [I.Boundaryless] in
private theorem eta_sum_eps3_eq_trace (X : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    ∑ c, ∑ k, ∑ e, eps3 k e c * X k e c =
      ∑ k, (wedgeStarMatrix k * Matrix.of (X k)).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, wedgeStarMatrix, Matrix.of_apply,
    Fin.sum_univ_three]
  ring

/-- **`c₁ = 0` from the structure of the jets** (trace over the `⋆`-basis of a positive
orthonormal frame). Inputs: the structural decomposition of `a ↦ ∇_{b_k}(tr ∇² U₀ a)(p)`
(`hΔ`, symmetric plus a contracted-Bianchi derivation) and the symmetry of
`a ↦ ∇_{b_k} (W (U₀ a))(p)` in `⋆`-coordinates (`hW`). -/
theorem sum_starCoord_dStar3_radialHeatCoefficient_one3_of_structure
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) (p : M)
    (b : Module.Basis (Fin 3) ℝ (TangentSpace I p))
    (hON : ∀ i j, g.inner p (b i) (b j) = if i = j then 1 else 0)
    (hvol : metricVolumeFormAt g o p ![b 0, b 1, b 2] = 1)
    (hΔ : ∃ (κ : ℝ) (N : Fin 3 → Fin 3 → Fin 3 → ℝ), (∀ a k d, N a k d = N a d k) ∧
      ∀ k : Fin 3, ∃ S : Matrix (Fin 3) (Fin 3) ℝ, Sᵀ = S ∧
        ∀ (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) (c : Fin 3),
          starCoord (⇑b) ((LeviCivita g).alternating 2 (rawBundleConnLap g
            ((LeviCivita g).alternating 2) (radialHeatLeadingSection g p a)) p (b k)) c =
            ∑ e, (S + κ • derivationMatrix (bianchiSkew N k)) c e * starCoord (⇑b) a e)
    (hW : ∀ k e c : Fin 3,
      starCoord (⇑b) ((LeviCivita g).alternating 2 (fun y => metricTwoFormCurvaturePotential g y
        (radialHeatLeadingSection g p (starBasis b c) y)) p (b k)) e =
      starCoord (⇑b) ((LeviCivita g).alternating 2 (fun y => metricTwoFormCurvaturePotential g y
        (radialHeatLeadingSection g p (starBasis b e) y)) p (b k)) c)
    (β : Fin 3 → DifferentialForm I M 2)
    (hβ : ∀ c, ∀ᶠ y in 𝓝 p, β c y = radialHeatCoefficientSection g p 1 (starBasis b c) y) :
    ∑ c, starCoord (⇑b) (Analysis.dStar3 g o (β c) p) c = 0 := by
  obtain ⟨κ, N, hN, hS⟩ := hΔ
  choose S hSsymm hSeq using hS
  obtain ⟨U₁, hU₁, hpU₁, _, hs₁⟩ := radialHeatFirstSection_contMDiffOn g p
  obtain ⟨UF, hUF, hpUF, _, hsF⟩ := radialHeatLeadingSection_laplacian_sub_potential_contMDiffOn g p
  let Lap : (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) → ∀ y : M, TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ :=
    fun a => rawBundleConnLap g ((LeviCivita g).alternating 2) (radialHeatLeadingSection g p a)
  let Wf : (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) → ∀ y : M, TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ :=
    fun a y => metricTwoFormCurvaturePotential g y (radialHeatLeadingSection g p a y)
  have hnab : ∀ (c k : Fin 3),
      (LeviCivita g).alternating 2 (fun y => β c y) p (b k) =
        (1 / 2 : ℝ) • ((LeviCivita g).alternating 2 (Lap (starBasis b c)) p (b k) -
          (LeviCivita g).alternating 2 (Wf (starBasis b c)) p (b k)) := by
    intro c k
    have hU := ((hs₁ (starBasis b c)).contMDiffAt (hU₁.mem_nhds hpU₁)).mdifferentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have hcongr := ((LeviCivita g).alternating 2).isCovariantDerivativeOn.congr_of_eventuallyEq
      (s := Set.univ) (β c).mdifferentiableAt hU Filter.univ_mem (hβ c)
    have hF := ((hsF (starBasis b c)).contMDiffAt (hUF.mem_nhds hpUF)).mdifferentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have hWd : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
        (fun y => (⟨y, Wf (starBasis b c) y⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
          (fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) p :=
      ((metricTwoFormCurvaturePotential g).contMDiff.contMDiffAt.clm_bundle_apply
        (radialHeatLeadingSection_contMDiffAt g p (starBasis b c))).mdifferentiableAt
          (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have hadd := ((LeviCivita g).alternating 2).isCovariantDerivativeOn.add
      (s := Set.univ) hF hWd
    have hsum : (radialHeatFirstSource g p (starBasis b c) + Wf (starBasis b c)) =
        Lap (starBasis b c) := by
      funext y
      simp only [Pi.add_apply, radialHeatFirstSource, Lap, Wf, sub_add_cancel]
    have hadd' : (LeviCivita g).alternating 2 (Lap (starBasis b c)) p =
        (LeviCivita g).alternating 2 (radialHeatFirstSource g p (starBasis b c)) p +
          (LeviCivita g).alternating 2 (Wf (starBasis b c)) p := by
      rw [← hsum]
      exact hadd
    have hcongr' : (LeviCivita g).alternating 2 (fun y => β c y) p =
        (LeviCivita g).alternating 2 (radialHeatFirstSection g p (starBasis b c)) p := hcongr
    rw [hcongr', radialHeatFirstSection_nabla_center, hadd']
    simp only [_root_.add_apply, add_sub_cancel_right]
  have hcoord : ∀ c k e, starCoord (⇑b) ((LeviCivita g).alternating 2 (fun y => β c y) p (b k)) e =
      (1 / 2 : ℝ) * ((S k + κ • derivationMatrix (bianchiSkew N k)) e c -
        starCoord (⇑b) ((LeviCivita g).alternating 2 (Wf (starBasis b c)) p (b k)) e) := by
    intro c k e
    rw [hnab, starCoord_smul, sub_eq_add_neg, starCoord_add, ← neg_one_smul ℝ,
      starCoord_smul, hSeq k (starBasis b c) e]
    simp only [starCoord_starBasis, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    ring
  simp only [starCoord_dStar3 g o p b hON hvol, hcoord]
  rw [eta_sum_eps3_eq_trace]
  let SW : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ := fun k => Matrix.of fun e c =>
    starCoord (⇑b) ((LeviCivita g).alternating 2 (Wf (starBasis b c)) p (b k)) e
  have hSW : ∀ k, (SW k)ᵀ = SW k := by
    intro k
    ext e c
    exact (hW k e c).symm
  have hcore := sum_trace_wedgeStar_eq_zero (fun _ => 0) (fun k => (1 / 2 : ℝ) • (S k - SW k))
    (fun k => by rw [Matrix.transpose_smul, Matrix.transpose_sub, hSsymm, hSW])
    ((1 / 2 : ℝ) * κ) N hN
  rw [← hcore]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 2
  ext e c
  simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, zero_smul,
    zero_add, smul_eq_mul, SW]
  ring


/-- **`c₁ = 0` (trace over the `⋆`-basis of a positive orthonormal frame)**, given the
structural decomposition of `a ↦ ∇_{b_k}(tr ∇² U₀ a)(p)` (symmetric plus a contracted-Bianchi
derivation). -/
theorem sum_starCoord_dStar3_radialHeatCoefficient_one3_of_rawLap_structure
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) (p : M)
    (b : Module.Basis (Fin 3) ℝ (TangentSpace I p))
    (hON : ∀ i j, g.inner p (b i) (b j) = if i = j then 1 else 0)
    (hvol : metricVolumeFormAt g o p ![b 0, b 1, b 2] = 1)
    (hΔ : ∃ (κ : ℝ) (N : Fin 3 → Fin 3 → Fin 3 → ℝ), (∀ a k d, N a k d = N a d k) ∧
      ∀ k : Fin 3, ∃ S : Matrix (Fin 3) (Fin 3) ℝ, Sᵀ = S ∧
        ∀ (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) (c : Fin 3),
          starCoord (⇑b) ((LeviCivita g).alternating 2 (rawBundleConnLap g
            ((LeviCivita g).alternating 2) (radialHeatLeadingSection g p a)) p (b k)) c =
            ∑ e, (S + κ • derivationMatrix (bianchiSkew N k)) c e * starCoord (⇑b) a e)
    (β : Fin 3 → DifferentialForm I M 2)
    (hβ : ∀ c, ∀ᶠ y in 𝓝 p, β c y = radialHeatCoefficientSection g p 1 (starBasis b c) y) :
    ∑ c, starCoord (⇑b) (Analysis.dStar3 g o (β c) p) c = 0 :=
  sum_starCoord_dStar3_radialHeatCoefficient_one3_of_structure g o p b hON hvol hΔ
    (fun k e c => starCoord_nabla_potential_symm g p b hON (b k) e c) β hβ

end C1Assembly

end IndexTheory
