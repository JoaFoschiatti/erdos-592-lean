import RepetirK

/-!
# Componer columnas y etiquetar sus filas

La primera columna es la de menor peso. Para cada anchura m se genera
una tabla con las etiquetas 0, …, 2^m - 1, en ese orden.
-/
namespace Particion592.Nucleo
variable {x y n i k j u v h m : Nat}

def tam (m : Nat) := 1 <<< m
theorem tam_eq (m : Nat) : tam m = 2^m := Nat.one_shiftLeft _
theorem tam_pos (m : Nat) : 0<tam m := by rw [tam_eq];exact Nat.two_pow_pos _

def patron (m j : Nat) :=
  repetir (tam (j+1)) (llenas (tam j) 1 <<< tam j) (m-(j+1))

theorem bit_patron (hi : i<tam m) (hj : j<m) :
    (patron m j).testBit i=i.testBit j := by
  have hn := tam_pos (j+1)
  have r := Nat.mod_lt i hn
  have hq : i/tam (j+1) < 2^(m-(j+1)) := by
    rw [Nat.div_lt_iff_lt_mul hn,tam_eq,← Nat.pow_add,Nat.sub_add_cancel hj]
    rwa [tam_eq] at hi
  have z := bit_repetido (llenas (tam j) 1 <<< tam j) r (i/tam (j+1)) (m-(j+1))
  rw [Nat.div_add_mod,decide_eq_true hq,Bool.true_and,Nat.testBit_shiftLeft,llenas,
    Nat.mul_one,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one] at z
  rw [patron,llenas,Nat.mul_one,Nat.one_shiftLeft,z]
  have b : i%tam (j+1) < tam j+tam j := by
    simp only [tam_eq,Nat.pow_succ,Nat.mul_two] at r ⊢
    assumption
  have a := Nat.testBit_mod_two_pow i (j+1) j
  rw [decide_eq_true (by omega : j<j+1),Bool.true_and] at a
  rw [← tam_eq] at a
  have f : ∀ y : Nat, y<tam j+tam j → (y.testBit j = decide (y≥tam j)) := by
    intro y hy
    rw [Nat.testBit_eq_decide_div_mod_eq,← tam_eq]
    by_cases s : y<tam j
    · simp [Nat.div_eq_of_lt s,show ¬y≥tam j by omega]
    have t : y/tam j=1 := Nat.div_eq_of_lt_le (by simp;omega) (by rw [Nat.succ_mul];simp;omega)
    simp [t,show y≥tam j by omega]
  rw [← a,f _ b]
  simp [show i%tam (j+1)-tam j<tam j by have := tam_pos j;omega]

def apilar (n : Nat) (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => apilar n g k ||| subir n k (corte n 1 (g k))

theorem bit_apilar (hi : i<n) (g : Nat → Nat) (k j : Nat) :
    (fila n i (apilar n g k)).testBit j =
      (decide (j<k) && (g j).testBit i) := by
  induction k with
  | zero => simp [apilar,leer_cero hi]
  | succ k ih =>
    rw [apilar,leer_o hi,leer_subir hi,leer_corte hi,Nat.testBit_or,ih,Nat.testBit_shiftLeft,
      Nat.testBit_mod_two_pow]
    rcases Nat.lt_trichotomy j k with lt|eq|gt
    · simp [lt,show ¬j≥k by omega,show j<k+1 by omega]
    · subst j;simp [un_digito hi]
    simp [show ¬j<k by omega,show ¬j<k+1 by omega,show ¬j-k<1 by omega]

def indices (m : Nat) := apilar (tam m) (patron m) m
def constante (n k x : Nat) :=
  apilar n (fun j => if x.testBit j then llenas n 1 else 0) k

theorem leer_indices (hi : i<tam m) : fila (tam m) i (indices m)=i := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [indices,bit_apilar hi]
  by_cases lt : j<m
  · simp [lt,bit_patron hi lt]
  have p := Nat.lt_of_lt_of_le (show i<2^m by rwa [← tam_eq])
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega : m≤j))
  simp [lt,Nat.testBit_lt_two_pow p]

theorem leer_constante (hi : i<n) (k x : Nat) :
    fila n i (constante n k x)=x%2^k := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [constante,bit_apilar hi,Nat.testBit_mod_two_pow]
  split <;> simp_all [llenas,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one]

end Particion592.Nucleo
#print axioms Particion592.Nucleo.leer_indices
