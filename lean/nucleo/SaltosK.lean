import RotarK

/-!
# Transiciones al leer las letras interiores

Si se falla el máximo vigente hay que seguir el giro. Si se alcanza,
las opciones de continuación son exactamente las usadas con un cuatro.
-/
namespace Particion592.Nucleo

variable {n i h z q d b mascara : Nat} {A : Mundo} {t s f : Nodo} {r : Red}

def alojado (A : Mundo) (n : Nat) (t : Nodo) (q : Nat) :=
  A.w==28 && n≤A.n && corte A.n 28 q == q && franja A.n n 0 28 q==t.cuerpo

def saltar (A : Mundo) (n q d h : Nat) := franja A.n n 0 28 (destino A q d h)

theorem salto_fila (e : alojado A n t q) (a : Asociado A q d)
    (hi : i<n) (h : Nat) :
    fila n i (saltar A n q d h) = A.salto (t.filaDe n i).cuerpo h := by
  simp only [alojado,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at e
  obtain ⟨⟨⟨w,l⟩,eC⟩,u⟩ := e
  have j : 0+i<A.n := by omega
  have k := congrArg (fila n i) u
  rw [lee_franja hi j] at k
  have qq : fila A.n (0+i) q<2^28 := by
    have r := ancho_columna j eC
    exact r
  rw [Nat.mod_eq_of_lt qq] at k
  rw [saltar,lee_franja hi j,leer_destino a j]
  have k2 := ancho_salto (A:=A) (by omega) (fila A.n (0+i) q) h
  rw [w] at k2
  rw [Nat.mod_eq_of_lt k2]
  exact congrArg (fun b => A.salto b h) k

def pasada (n : Nat) (t : Nodo) (h : Nat) :=
  let g := dig n 9 t.codigo
  (neg n g &&& debajo n 6 t.codigo h &&& neg n (debajo n 2 t.codigo (h-1))) |||
  (g &&& compararDos n 6 t.codigo (h-1))

def insuficiente (n : Nat) (t : Nodo) (h : Nat) :=
  dig n 10 t.codigo &&& neg n (debajo n 2 t.codigo h)

theorem pasa_fila (hi : i<n) (hh : 0<h) (t : Nodo) :
    (pasada n t h).testBit i ↔ (t.filaDe n i).vuelta.interior h := by
  simp only [pasada,Nat.testBit_and,Nat.testBit_or,lee_neg hi,lee_dig hi,
    lee_debajo hi,lee_compara hi,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',
    decide_eq_true_eq,decide_eq_false_iff_not,Vuelta.interior,Nodo.vuelta,Nodo.cota,Nodo.filaDe]
  cases (fila n i t.codigo).testBit 9 <;> simp <;> omega

theorem falta_fila (hi : i<n) (t : Nodo) (h : Nat) :
    (insuficiente n t h).testBit i=(t.filaDe n i).vuelta.falla h := by
  simp only [insuficiente,Nat.testBit_and,lee_neg hi,lee_dig hi,lee_debajo hi,
    Nodo.vuelta,Nodo.cota,Nodo.filaDe,Vuelta.falla]
  have e : ∀ z : Nat, (!decide (z<h))=decide (h<z+1) := by
    intro z
    by_cases q : z<h
    · simp [q,show ¬h<z+1 by omega]
    simp [q,show h<z+1 by omega]
  rw [e]
  congr 2

def enFija (n : Nat) (t : Nodo) (h : Nat) :=
  elige n (compararDos n 2 t.codigo (h-1)) t.una 0

def enGiro (n : Nat) (t f : Nodo) (h : Nat) :=
  elige n (pasada n t h) (elige n (insuficiente n t h) f.cuerpo t.una) 0

theorem cota_elige {x y : Nat} (hi : i<n) (p : Nat) :
    fila n i (elige n p x y) < 2^28 := cota_corte hi 28 _

theorem filaFija (hi : i<n) (hh : 0<h) (p : t.normal n) :
    fila n i (enFija n t h)=if h=(t.filaDe n i).cota then (t.filaDe n i).una else 0 := by
  have f : fila n i t.una<2^28 := (cabe_nodo p hi).una
  rw [enFija,lee_elige hi _ f (by rw [leer_cero hi];decide),lee_compara hi,leer_cero hi]
  by_cases e : h=zona 2 2 (fila n i t.codigo)+1
  · simp [e,Nodo.cota,Nodo.filaDe]
  simp [show zona 2 2 (fila n i t.codigo)≠h-1 by omega,e,Nodo.cota,Nodo.filaDe]

theorem filaGiro (hi : i<n) (hh : 0<h) (p : t.normal n) (u : f.normal n) :
    fila n i (enGiro n t f h) =
      (t.filaDe n i).vuelta.destino (t.filaDe n i).oferta (f.filaDe n i).oferta h := by
  have a : fila n i t.una<2^28 := (cabe_nodo p hi).una
  have b : fila n i f.cuerpo<2^28 := (cabe_nodo u hi).cuerpo
  rw [enGiro,lee_elige hi _ (cota_elige hi _) (by rw [leer_cero hi];decide),
     lee_elige hi _ b a,leer_cero hi,falta_fila hi]
  by_cases e : (pasada n t h).testBit i
  · have j := (pasa_fila hi hh t).mp e
    unfold Vuelta.interior at j
    rw [Vuelta.destino,ite_eq_left e,ite_eq_left j];rfl
  have j := mt (pasa_fila hi hh t).mpr e
  unfold Vuelta.interior at j
  rw [Vuelta.destino,ite_eq_right e,ite_eq_right j]

def saltaBien (A : Mundo) (n : Nat) (t f : Nodo) (q d h : Nat) :=
  donde n 28 (t.clase n 1) (saltar A n q d h) (enFija n t h) &&
  donde n 28 (t.clase n 2) (saltar A n q d h) (enGiro n t f h)

def saltos (A : Mundo) (n : Nat) (t f : Nodo) (q d : Nat) :=
  alojado A n t q && saltaBien A n t f q d 1 &&
     saltaBien A n t f q d 2 && saltaBien A n t f q d 3

theorem interiores (e : saltos A n t f q d) (a : Asociado A q d)
    (p : t.normal n) (u : f.normal n) (hi : i<n) (hh : 0<h) (hs : h≤3) :
    let x := t.filaDe n i
    let y := f.filaDe n i
    (x.tipo=1 → A.salto x.cuerpo h=if h=x.cota then x.una else 0) ∧
    (x.tipo=2 → A.salto x.cuerpo h=x.vuelta.destino x.oferta y.oferta h) := by
  obtain ⟨k,r⟩ := Bool.and_eq_true_iff.mp e
  obtain ⟨k,b⟩ := Bool.and_eq_true_iff.mp k
  obtain ⟨c,g⟩ := Bool.and_eq_true_iff.mp k
  have v : saltaBien A n t f q d h := by
    rcases show h=1 ∨ h=2 ∨ h=3 by omega with rfl|rfl|rfl <;> assumption
  obtain ⟨l,s⟩ := Bool.and_eq_true_iff.mp v
  have sr := salto_fila c a hi h
  have bound : fila n i (saltar A n q d h)<2^28 := by
    have hj : 0+i<A.n := by
      simp only [alojado,Bool.and_eq_true,decide_eq_true_eq] at c
      omega
    rw [saltar,lee_franja hi hj]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  constructor
  · intro z
    exact sr.symm.trans ((lee_donde28 hi l ((clase_fila hi t 1).mpr z) bound
      (cota_elige hi _)).trans (filaFija hi hh p))
  intro z
  exact sr.symm.trans ((lee_donde28 hi s ((clase_fila hi t 2).mpr z) bound
    (cota_elige hi _)).trans (filaGiro hi hh p u))

end Particion592.Nucleo
#print axioms Particion592.Nucleo.interiores
