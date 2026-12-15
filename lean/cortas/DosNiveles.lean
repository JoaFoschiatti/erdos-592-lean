import Recetas
import Cortas592

/-!
# Cotas uniformes en uno y dos niveles sin las tablas grandes

El estado guarda la paridad y tres lecturas por receta. Se da una lista
finita de estados y se comprueba que contiene el inicio, es cerrada para
las letras permitidas y acepta en cada estado de paridad impar.
-/
namespace Particion592.Reflejo.Cortas
open Particion592.Verificador
set_option maxHeartbeats 0
set_option maxRecDepth 65536

abbrev Trio := Posicion × Posicion × Posicion
abbrev Estado := Bool × List Trio

def primera (p : Receta) : Trio :=
  ((preparar p 0 1 .activo).inicio,(preparar p 0 2 .primero).inicio,
    (preparar p 1 2 .segundo).inicio)

def paso (t : Trio) (k : Nat) : Trio := (mover t.1 k,mover t.2.1 k,mover t.2.2 k)
def cumple (u : Posicion) : Bool := (mover (mover u 4) 4).2.2.contains []
def sirve (t : Trio) : Bool := cumple t.1 && cumple t.2.1 && cumple t.2.2
def inicial (ps : List Receta) : Estado := (false,ps.map primera)
def siguiente (s : Estado) (k : Nat) : Estado := (!s.1,s.2.map (paso · k))
def bueno (s : Estado) : Bool := !s.1 || s.2.any sirve

def cerrado (alf : List Nat) (D : Nat) (ps : List Receta) (l : List Estado) : Bool :=
  ps.all (fun p => decide (p.perfil.numero ≤ D+3)) &&
  l.contains (inicial ps) &&
  l.all (fun s => bueno s && alf.all (fun k => l.contains (siguiente s k)))

def pasoTodos (alf : List Nat) (l : List Estado) :=
  (l ++ l.flatMap fun s => alf.map (siguiente s)).eraseDups

def explorar (alf : List Nat) (ps : List Receta) : Nat → List Estado
  | 0 => [inicial ps]
  | n+1 => pasoTodos alf (explorar alf ps n)

def una := [receta "a44b44c14"]
def dos := una ++ [receta "b44a24c44", receta "a44C24b11c24"]

def recorrer (p : Receta) (w : Palabra) : Trio :=
  let t := primera p
  (w.foldl mover t.1,w.foldl mover t.2.1,w.foldl mover t.2.2)

def saldo (ps : List Receta) (w : Palabra) : Estado :=
  (decide (w.length%2=1), ps.map (fun p => recorrer p w))

theorem actualizar (ps : List Receta) (w : Palabra) (k : Nat) :
    saldo ps (w++[k]) = siguiente (saldo ps w) k := by
  apply Prod.ext
  · by_cases t : w.length%2=1
    · have f : ¬(w.length+1)%2=1 := by omega
      simp [saldo,siguiente,t,f]
    · have g : (w.length+1)%2=1 := by omega
      simp [saldo,siguiente,t,g]
  · simp only [saldo,siguiente,List.map_map]
    apply List.map_congr_left
    intro p _
    simp only [Function.comp_apply,recorrer,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rfl

theorem general {alf : List Nat} {D : Nat} {ps : List Receta} {l : List Estado}
    (h : cerrado alf D ps l) {w : Palabra} (hw : ∀ k ∈ w, k ∈ alf)
    (o : w.length%2=1) : realizable w D := by
  simp only [cerrado,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,decide_eq_true_eq] at h
  obtain ⟨⟨num,inicio⟩,sigue⟩ := h
  have sal (v : Palabra) (hv : ∀ k ∈ v, k ∈ alf) : saldo ps v ∈ l := by
    have rot (u : Palabra) (hu : ∀ k ∈ u, k ∈ alf) : saldo ps u.reverse ∈ l := by
      induction u with
      | nil => exact inicio
      | cons x u ih =>
        rw [List.reverse_cons,actualizar]
        exact (sigue _ (ih fun k g => hu _ (List.mem_cons_of_mem _ g))).2 x
          (hu _ List.mem_cons_self)
    simpa only [List.reverse_reverse] using
      (rot v.reverse fun k e => hv _ (List.mem_reverse.mp e))
  have b := (sigue _ (sal w hw)).1
  simp only [bueno,saldo,o,decide_true,Bool.not_true,Bool.false_or,List.any_eq_true] at b
  obtain ⟨t,u,s⟩ := b
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp u
  simp only [sirve,Bool.and_eq_true] at s
  exact suficientes p.correcta (num _ hp)
    ⟨bien_preparado s.1.1,bien_preparado s.1.2,bien_preparado s.2⟩

theorem nivelUno : cerrado [1] 2 una (explorar [1] una 2) := by decide +kernel
theorem nivelDos : cerrado [1,2] 3 dos (explorar [1,2] dos 3) := by decide +kernel

def Uniforme (alf : List Nat) (D : Nat) : Prop :=
  ∀ w : Palabra, (∀ k ∈ w, k ∈ alf) → w.length%2=1 → realizable w D

theorem mono {w : Palabra} {c d : Nat} (h : realizable w c) (l : c≤d) : realizable w d := by
  obtain ⟨a,b,e,f,g⟩ := h
  exact ⟨a,b,e,f,Nat.le_trans g l⟩

theorem una_letra (D : Nat) : Uniforme [1] D ↔ 2 ≤ D := by
  constructor
  · intro h
    exact (ejemplo2 D).mp (h [1] (by simp) rfl)
  intro h w v o
  exact mono (general nivelUno v o) h

theorem dos_letras (D : Nat) : Uniforme [1,2] D ↔ 3 ≤ D := by
  constructor
  · intro h
    exact (ejemplo3 D).mp (h [1,1,2,1,1] (by simp) rfl)
  intro h w v o
  exact mono (general nivelDos v o) h

end Particion592.Reflejo.Cortas

#check Particion592.Reflejo.Cortas.una_letra
#print axioms Particion592.Reflejo.Cortas.una_letra
#check Particion592.Reflejo.Cortas.dos_letras
#print axioms Particion592.Reflejo.Cortas.dos_letras
