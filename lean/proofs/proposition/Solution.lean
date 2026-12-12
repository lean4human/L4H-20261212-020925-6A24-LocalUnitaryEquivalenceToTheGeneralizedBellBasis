import Target

open scoped Matrix BigOperators

private abbrev BellWitness.Index := Fin 4 × Fin 4
private abbrev BellWitness.Mat := Matrix (Fin 4) (Fin 4) ℂ

private def BellWitness.pauli (i : BellWitness.Index) : Matrix (Fin 4) (Fin 4) ℤ :=
  fun a b =>
    if b.val = a.val ^^^ i.1.val then
      if (a.val &&& i.2.val).testBit 0 == (a.val &&& i.2.val).testBit 1 then 1 else -1
    else 0

private noncomputable def BellWitness.basis (i : BellWitness.Index) : BellWitness.Mat :=
  (2 : ℂ)⁻¹ • (BellWitness.pauli i).map (Int.castRingHom ℂ)

private theorem BellWitness.orthogonal (i j : BellWitness.Index) :
    (∑ a, ∑ b, BellWitness.pauli i a b * BellWitness.pauli j a b) =
      (if i = j then 4 else 0) := by
  rcases i with ⟨i, s⟩
  rcases j with ⟨j, t⟩
  fin_cases i <;> fin_cases j <;> revert s t <;> decide

private theorem BellWitness.rows (i : BellWitness.Index) (a c : Fin 4) :
    (∑ b, BellWitness.pauli i a b * BellWitness.pauli i c b) =
      (if a = c then 1 else 0) := by
  rcases i with ⟨i, s⟩
  fin_cases i <;> revert s a c <;> decide

private def BellWitness.relative (i j : BellWitness.Index) : Matrix (Fin 4) (Fin 4) ℤ :=
  BellWitness.pauli i * (BellWitness.pauli j)ᵀ

private theorem BellWitness.square_int (i j : BellWitness.Index) :
    BellWitness.relative i j * BellWitness.relative i j =
      ((BellWitness.relative i j * BellWitness.relative i j) 0 0) • 1 := by
  rcases i with ⟨i, s⟩
  rcases j with ⟨j, t⟩
  fin_cases i <;> fin_cases j <;> revert s t <;> decide

private theorem BellWitness.cast_transpose (A : Matrix (Fin 4) (Fin 4) ℤ) :
    (A.map (Int.castRingHom ℂ))ᴴ = Aᵀ.map (Int.castRingHom ℂ) := by
  ext a b
  simp

private theorem BellWitness.square (i j : BellWitness.Index) :
    ∃ c : ℂ, (BellWitness.basis i * (BellWitness.basis j)ᴴ) *
      (BellWitness.basis i * (BellWitness.basis j)ᴴ) = c • 1 := by
  let Z := BellWitness.relative i j
  let z := (Z * Z) 0 0
  let f : ℤ →+* ℂ := Int.castRingHom ℂ
  have hcast := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℤ => M.map f)
    (BellWitness.square_int i j)
  change (Z * Z).map f = (z • 1 : Matrix (Fin 4) (Fin 4) ℤ).map f at hcast
  have hscaled : (z • 1 : Matrix (Fin 4) (Fin 4) ℤ).map f = f z • (1 : BellWitness.Mat) := by
    ext a b
    change (↑(z * (1 : Matrix (Fin 4) (Fin 4) ℤ) a b) : ℂ) =
      (z : ℂ) * (1 : BellWitness.Mat) a b
    by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
  rw [Matrix.map_mul, hscaled] at hcast
  have hrel : BellWitness.basis i * (BellWitness.basis j)ᴴ =
      ((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹) • Z.map f := by
    simp only [BellWitness.basis, Matrix.conjTranspose_smul, BellWitness.cast_transpose,
      star_inv₀, star_ofNat, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [show Z.map f = _ from Matrix.map_mul]
  rw [hrel, Matrix.smul_mul, Matrix.mul_smul, hcast, smul_smul, smul_smul]
  exact ⟨_, rfl⟩

private theorem BellWitness.action (U V A : BellWitness.Mat) (a b : Fin 4) :
    (U * A * Vᵀ) a b =
      ∑ x, ∑ y, U a x * V b y * A x y := by
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
  congr 1
  funext x
  congr 1
  funext y
  ring

private theorem BellWitness.invariant (U V A B : BellWitness.Mat) {c : ℂ}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (h : (A * Bᴴ) * (A * Bᴴ) = c • 1) :
    let T := (U * A * Vᵀ) * (U * B * Vᵀ)ᴴ
    T * T = c • 1 := by
  have hV' : Vᵀ * (Vᵀ)ᴴ = 1 := by
    rw [Matrix.conjTranspose_transpose_eq_transpose_conjTranspose, ← Matrix.transpose_mul,
      hV, Matrix.transpose_one]
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hT : (U * A * Vᵀ) * (U * B * Vᵀ)ᴴ = U * (A * Bᴴ) * Uᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᵀ, hV', one_mul]
  dsimp only
  rw [hT]
  calc
    _ = U * ((A * Bᴴ) * ((Uᴴ * U) * (A * Bᴴ))) * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = c • 1 := by rw [hU, one_mul, h, Matrix.mul_smul, mul_one, Matrix.smul_mul, hU']

private def BellWitness.shift : BellWitness.Mat :=
  fun a b => if b.val = (a.val + 1) % 4 then 1 else 0

private theorem BellWitness.shift_square : (BellWitness.shift * BellWitness.shift) 0 2 = 1 := by
  norm_num [BellWitness.shift, Matrix.mul_apply, Fin.sum_univ_four]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hcast (z : ℤ) : (Int.castRingHom ℂ) z = (z : ℂ) := rfl
  have hscale (x y : ℂ) : (2 : ℂ)⁻¹ * x * ((2 : ℂ)⁻¹ * y) =
      (4 : ℂ)⁻¹ * (x * y) := by ring
  have horth : ∀ i j : BellWitness.Index,
      (∑ a, ∑ b, star (BellWitness.basis i a b) * BellWitness.basis j a b) =
      (if i = j then 1 else 0) := by
    intro i j
    have hi := congrArg (Int.castRingHom ℂ) (BellWitness.orthogonal i j)
    simp only [map_sum, map_mul] at hi
    simp only [hcast] at hi
    simp only [BellWitness.basis, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      hcast, star_mul', star_inv₀, star_ofNat, star_intCast]
    simp_rw [hscale, ← Finset.mul_sum]
    rw [hi]
    split <;> norm_num
  have hrows : ∀ (i : BellWitness.Index) (a c : Fin 4),
      (∑ b, BellWitness.basis i a b * star (BellWitness.basis i c b)) =
      (if a = c then (4 : ℂ)⁻¹ else 0) := by
    intro i a c
    have hi := congrArg (Int.castRingHom ℂ) (BellWitness.rows i a c)
    simp only [map_sum, map_mul] at hi
    simp only [hcast] at hi
    simp only [BellWitness.basis, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      hcast, star_mul', star_inv₀, star_ofNat, star_intCast]
    simp_rw [hscale, ← Finset.mul_sum]
    rw [hi]
    split <;> norm_num
  obtain ⟨U, V, relabel, phase, hU, hV, hphase, heq⟩ :=
    h 4 (by decide) BellWitness.basis horth (by simpa using hrows)
  let i : BellWitness.Index := relabel.symm (1, 0)
  let j : BellWitness.Index := relabel.symm (0, 0)
  have hi : relabel i = (1, 0) := relabel.apply_symm_apply _
  have hj : relabel j = (0, 0) := relabel.apply_symm_apply _
  have hsqrt : Real.sqrt (4 : ℝ) = 2 := by norm_num
  have ha : U * BellWitness.basis i * Vᵀ = (phase i * (2 : ℂ)⁻¹) • BellWitness.shift := by
    ext a b
    rw [BellWitness.action]
    specialize heq i a b
    simp only [hi, Fin.val_one, Fin.val_zero, Nat.cast_zero,
      mul_zero, Complex.exp_zero, mul_one] at heq
    simpa [BellWitness.shift, Matrix.smul_apply, hsqrt, mul_ite] using heq
  have hb : U * BellWitness.basis j * Vᵀ = (phase j * (2 : ℂ)⁻¹) • 1 := by
    ext a b
    rw [BellWitness.action]
    specialize heq j a b
    simp only [hj, Fin.val_zero, Nat.cast_zero,
      Nat.add_zero, Nat.mod_eq_of_lt a.isLt, mul_zero, Complex.exp_zero, mul_one] at heq
    simpa [Matrix.smul_apply, Matrix.one_apply, Fin.ext_iff, eq_comm, hsqrt, mul_ite] using heq
  obtain ⟨c, hc⟩ := BellWitness.square i j
  have inv := BellWitness.invariant U V (BellWitness.basis i) (BellWitness.basis j) hU hV hc
  dsimp only at inv
  rw [ha, hb] at inv
  let scale := (phase i * (2 : ℂ)⁻¹) * star (phase j * (2 : ℂ)⁻¹)
  have hproduct :
      ((phase i * (2 : ℂ)⁻¹) • BellWitness.shift) *
        (((phase j * (2 : ℂ)⁻¹) • (1 : BellWitness.Mat))ᴴ) = scale • BellWitness.shift := by
    simp [scale, Matrix.conjTranspose_smul, smul_smul, mul_comm]
  rw [hproduct, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at inv
  have hentry := congrArg (fun M : BellWitness.Mat => M 0 2) inv
  simp [Matrix.smul_apply, BellWitness.shift_square,
    show (0 : Fin 4) ≠ 2 by decide] at hentry
  have hnonzero (k : BellWitness.Index) : phase k ≠ 0 := by
    intro hzero
    have hk := hphase k
    rw [hzero] at hk
    norm_num at hk
  exact (mul_ne_zero (mul_ne_zero (hnonzero i) (by norm_num))
    (star_ne_zero.mpr (mul_ne_zero (hnonzero j) (by norm_num)))) hentry
