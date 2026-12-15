import PermutarK

/-!
# Lecturas sucesivas de filas compactas

El número del índice de bit contiene el número de fila y el de columna.
La transposición se implementa permutando las cifras del índice. Basta
comprobar la permutación sobre las posiciones de esas cifras.
-/
namespace Particion592.Nucleo

abbrev Cambios := List (Nat × Nat)

def mueve : Cambios → Nat → Nat
  | [],j => j
  | (a,b)::l,j => perm a b (mueve l j)

def posicion : Cambios → Nat → Nat
  | [],x => x
  | (a,b)::l,x => posicion l (cambia a b x)

def opera (d : Nat) : Cambios → Nat → Nat
  | [],x => x
  | (a,b)::l,x => intercambio d a b (opera d l x)

def rotar (s k : Nat) := (List.range (k/2)).map fun j => (s+j,s+k-1-j)

def transposicion (m b : Nat) : Cambios :=
  rotar 0 b ++ rotar b m ++ rotar 0 (m+b)

def ordenado (m b : Nat) :=
  let l := transposicion m b
  l.all (fun u => u.1 < u.2 && u.2<m+b) &&
  (List.range (m+b)).all (fun j => mueve l j == (if j<m then b+j else j-m))

def volcar (m b x : Nat) := opera (m+b) (transposicion m b) x

variable {l : Cambios} {i j k a d m b x : Nat}

def IndicesBuenos (l : Cambios) (d : Nat) :=
  l.all (fun u => u.1<u.2 && u.2<d) = true

private theorem extra (h : IndicesBuenos ((i,j)::l) d) :
    i<j ∧ j<d ∧ IndicesBuenos l d := by
  simp only [IndicesBuenos,List.all_cons,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at *
  exact h

theorem mueve_alto (p : IndicesBuenos l d) (h : d≤k) :
    mueve l k=k := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    obtain ⟨a,b⟩ := u
    obtain ⟨a1,b1,v⟩ := extra p
    rw [mueve,ih v,perm]
    split <;> first | omega | split <;> omega

theorem mueve_cifra (p : IndicesBuenos l d) (x k : Nat) :
    (posicion l x).testBit k = x.testBit (mueve l k) := by
  induction l generalizing x with
  | nil => rfl
  | cons u l ih =>
    obtain ⟨a,b⟩ := u
    obtain ⟨a1,_,v⟩ := extra p
    rw [posicion,mueve,ih v,cambio_dato _ _ a1]

theorem mueve_bit (p : IndicesBuenos l d) (h : i<tam d) (x : Nat) :
    (opera d l x).testBit i=x.testBit (posicion l i) := by
  induction l generalizing i with
  | nil => rfl
  | cons u l ih =>
    obtain ⟨a,b⟩ := u
    obtain ⟨a1,b1,v⟩ := extra p
    rw [opera,posicion,intercambio_bit _ h a1 b1,ih v (cambio_rango h a1 b1)]

theorem junto (hi : i<tam m) (hj : j<tam b) : tam b*i+j < tam (m+b) := by
  rw [tam_eq,tam_eq,Nat.add_comm m b,Nat.pow_add]
  exact (distribucion (by rwa [← tam_eq] : j<2^b)).mpr (by rwa [← tam_eq])

theorem traspuesta (p : ordenado m b) (hi : i<tam m) (hj : j<tam b) :
    posicion (transposicion m b) (tam b*i+j) = tam m*j+i := by
  obtain ⟨z,f⟩ := Bool.and_eq_true_iff.mp p
  have g : IndicesBuenos (transposicion m b) (m+b) := z
  apply Nat.eq_of_testBit_eq
  intro k
  rw [mueve_cifra g]
  by_cases h : k<m+b
  · have u := eq_of_beq (List.all_eq_true.mp f _ (List.mem_range.mpr h))
    rw [u,tam_eq,tam_eq,Nat.testBit_two_pow_mul_add _ (show i<2^m by rwa [← tam_eq]),
      Nat.testBit_two_pow_mul_add _ (show j<2^b by rwa [← tam_eq])]
    by_cases a : k<m
    · simp [a,show ¬ b+k<b by omega]
    simp [a,show k-m<b by omega]
  rw [mueve_alto g (by omega : m+b≤k)]
  have b1 := junto hi hj
  have b2 := junto hj hi
  rw [tam_eq (m+b)] at b1
  rw [tam_eq (b+m),Nat.add_comm b m] at b2
  have g2 := Nat.pow_le_pow_right (by decide : 0<2) (by omega : m+b≤k)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b1 g2),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b2 g2)]

theorem leer_volcado (p : ordenado m b) (hi : i<tam m) (x : Nat) :
    zona (tam b*i) (tam b) (volcar m b x) = fila (tam m) i x % 2^(tam b) := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [zona,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,volcar,cifra hi]
  by_cases h : j<tam b
  · have v : IndicesBuenos (transposicion m b) (m+b) := (Bool.and_eq_true_iff.mp p).1
    rw [mueve_bit v (junto hi h),traspuesta p hi h]
  simp [h]

example : ordenado 17 5 := by decide +kernel
example : ordenado 16 8 := by decide +kernel
example : ordenado 12 6 := by decide +kernel

end Particion592.Nucleo
#print axioms Particion592.Nucleo.leer_volcado
