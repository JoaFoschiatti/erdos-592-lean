import FilasK

/-!
# Repetición de la máscara de una columna

El indicador de cada fila se copia en los planos de cifras que se vayan
a leer. Se duplica sucesivamente el número de copias.
-/
namespace Particion592.Nucleo
variable {x y z n i k j u v h : Nat}

def repetir (n x : Nat) : Nat → Nat
  | 0 => corte n 1 x
  | h+1 =>
    let y := repetir n x h
    y ||| subir n (1 <<< h) y

theorem bit_repetido (x : Nat) (hi : i<n) (j h : Nat) :
    (repetir n x h).testBit (n*j+i) = (decide (j < 2^h) && x.testBit i) := by
  induction h generalizing j with
  | zero =>
    simp only [repetir,corte,Nat.testBit_and,llenas,Nat.one_shiftLeft,
      Nat.testBit_two_pow_sub_one,distribucion hi]
    by_cases a : j=0
    · subst j; simp
    simp [show ¬j<1 by omega]
  | succ h ih =>
    rw [repetir,Nat.testBit_or,ih,subir,Nat.one_shiftLeft,Nat.testBit_shiftLeft]
    have ha := distribucion (j:=j) (k:=2^h) hi
    rw [Nat.pow_succ]
    by_cases a : j<2^h
    · simp [a,show ¬n*j+i≥n*2^h by omega,show j<2^h*2 by omega]
    have h1 : n*j+i≥n*2^h := by omega
    have h2 : n*j+i-n*2^h=n*(j-2^h)+i := by
      have := Nat.mul_le_mul_left n (by omega : 2^h≤j)
      rw [Nat.mul_sub];omega
    rw [h2,ih]
    simp [a,h1,show j-2^h<2^h ↔ j<2^h*2 by omega]

def opcion (b x y : Nat) := y ^^^ ((x ^^^ y) &&& b)

theorem opcion_cifra (b x y k : Nat) :
    (opcion b x y).testBit k = if b.testBit k then x.testBit k else y.testBit k := by
  simp only [opcion,Nat.testBit_and,Nat.testBit_xor]
  cases b.testBit k <;> cases x.testBit k <;> cases y.testBit k <;> rfl

theorem coincide (hi : i<n)
    (e : ∀ j, j < u → x.testBit (n*j+i) = y.testBit (n*j+k)) (hk : k<n) :
    fila n i (corte n u x) = fila n k (corte n u y) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [leer_corte hi,leer_corte hk,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,
    cifra hi,cifra hk]
  by_cases h : j<u
  · rw [e j h]
  simp [h]

structure Giro where
  distancia : Nat
  tomaIzq : Nat
  tomaDer : Nat

def izq (g : Giro) := g.tomaIzq <<< g.distancia
def der (g : Giro) (n : Nat) := g.tomaDer &&& (llenas n 1 >>> g.distancia)

def girar (n h x : Nat) (g : Giro) :=
  opcion (repetir n (izq g) h) (x <<< g.distancia)
    (opcion (repetir n (der g n) h) (x >>> g.distancia) x)

theorem gira_fila (x : Nat) (g : Giro) (hi : i<n) (hu : u≤2^h) :
    ∃ k<n, fila n i (corte n u (girar n h x g)) = fila n k (corte n u x) := by
  by_cases l : (izq g).testBit i
  · have bound : i≥g.distancia := by
      simp only [izq,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at l
      exact l.1
    refine ⟨i-g.distancia, by omega,coincide hi ?_ (by omega)⟩
    intro j hj
    have le := Nat.lt_of_lt_of_le hj hu
    have a : n*j+i≥g.distancia := by omega
    simp [girar,opcion_cifra,bit_repetido _ hi,le,l,Nat.testBit_shiftLeft,
      a,show n*j+i-g.distancia=n*j+(i-g.distancia) by omega]
  by_cases r : (der g n).testBit i
  · have bound : g.distancia+i<n := by
      simp only [der,Nat.testBit_and,Nat.testBit_shiftRight,llenas,Nat.one_shiftLeft,
        Nat.testBit_two_pow_sub_one,Nat.mul_one,Bool.and_eq_true,decide_eq_true_eq] at r
      exact r.2
    refine ⟨g.distancia+i,bound,coincide hi ?_ bound⟩
    intro j hj
    have le := Nat.lt_of_lt_of_le hj hu
    simp [girar,opcion_cifra,bit_repetido _ hi,le,l,r,Nat.testBit_shiftRight,
      Nat.add_left_comm g.distancia (n*j) i]
  refine ⟨i,hi,coincide hi ?_ hi⟩
  intro j hj
  have le := Nat.lt_of_lt_of_le hj hu
  simp [girar,opcion_cifra,bit_repetido _ hi,le,l,r]

def ruta (n h : Nat) : List Giro → Nat → Nat
  | [],x => x
  | g::l,x => ruta n h l (girar n h x g)

theorem ruta_fila (x : Nat) (l : List Giro) (hi : i<n) (hu : u≤2^h) :
    ∃ k<n, fila n i (corte n u (ruta n h l x)) = fila n k (corte n u x) := by
  induction l generalizing x i with
  | nil => exact ⟨i,hi,rfl⟩
  | cons g l ih =>
    obtain ⟨j,hj,t⟩ := ih (girar n h x g) hi
    obtain ⟨k,hk,v⟩ := gira_fila x g hj hu
    exact ⟨k,hk,t.trans v⟩

end Particion592.Nucleo
#print axioms Particion592.Nucleo.ruta_fila
