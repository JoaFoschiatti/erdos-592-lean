import Tabular

/-!
# Reflejar un lenguaje y concatenar dos lenguajes separados por un tres
-/
namespace Particion592.Verificador

variable {a b c : AF} {x y w : Palabra} {j k : Nat}

def completa (d : AF) : Bool :=
  0<d.size && todos d.size (fun i => tresLetras fun k => paso d i k < d.size)

theorem dentro (h : completa a) (i : Nat) (hi : i<a.size) (u : Letra k) :
    paso a i k < a.size :=
  of_decide_eq_true (tres_son (todos_valen (Bool.and_eq_true_iff.mp h).2 hi) u)

theorem valido {i : Nat} (h : completa a) (hi : i<a.size) (v : Valida w) :
    (motor a).corre i w < a.size := by
  induction w generalizing i with
  | nil => exact hi
  | cons m w ih => exact ih (dentro h _ hi v.partir.1) v.partir.2

def atras (d : AF) (s : List Nat) (k : Nat) :=
  (List.range d.size).filter fun i => s.contains (paso d i k)

def espejo (d : AF) : Motor (List Nat) :=
  ⟨(List.range d.size).filter fun i => (fila d i).final,atras d,fun s => s.contains 0⟩

def inverso (d : AF) : Option AF := if completa d then compilar (espejo d) else none

theorem desde_atras (h : completa a) (v : Valida w) (s : List Nat) (i : Nat) (hi : i<a.size) :
    i ∈ (espejo a).corre s w ↔ (motor a).corre i w.reverse ∈ s := by
  induction w generalizing s with
  | nil => rfl
  | cons k w ih =>
    rw [Motor.corre_cons,ih v.partir.2,List.reverse_cons,Motor.corre_append]
    change _ ∈ atras a s k ↔ paso a ((motor a).corre i w.reverse) k ∈ s
    have q := valido h hi v.partir.2.girar
    simp [atras,q]

theorem espejo_bien (h : completa a) (v : Valida w) :
    (espejo a).dice w=true ↔ acepta a w.reverse=true := by
  have nz : 0<a.size := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  change ((espejo a).corre (espejo a).inicio w).contains 0=true ↔ _
  rw [List.contains_iff_mem,desde_atras h v _ _ nz]
  have q := valido h nz v.girar
  change _ ∈ (List.range a.size).filter (fun i => (fila a i).final) ↔ _
  rw [List.mem_filter,List.mem_range,and_iff_right q]
  rfl

theorem inverso_bien (h : inverso a=some b) (v : Valida w) :
    acepta b w=true ↔ acepta a w.reverse=true := by
  unfold inverso at h
  split at h
  · next co =>
    rw [compilar_bien h v]
    exact espejo_bien co v
  contradiction

/-- Al leer un separador desde un estado de aceptación del primero,
el estado inicial del segundo se añade a los alcanzables. -/
def extender (a b : AF) (p : Nat × List Nat) (k : Nat) : Nat × List Nat :=
  let q := (p.2.map fun j => paso b j k).eraseDups
  (paso a p.1 k, if k=3 ∧ (fila a p.1).final then 0::q else q)

def cadena (a b : AF) : Motor (Nat × List Nat) :=
  ⟨(0,[]),extender a b,fun p => p.2.any fun i => (fila b i).final⟩

def concatenar (a b : AF) := compilar (cadena a b)

theorem desde_fin {α : Type} {motive : List α → Prop} (l : List α) (nil : motive [])
    (anexar : ∀ t a, motive t → motive (t++[a])) : motive l := by
  have g (t : List α) : motive t.reverse := by
    induction t with
    | nil => exact nil
    | cons a t ih => rw [List.reverse_cons];exact anexar t.reverse a ih
  simpa using g l.reverse

theorem separador (a b : AF) (w : Palabra) :
    let t := (cadena a b).corre (0,[]) w
    t.1=(motor a).corre 0 w ∧
    ∀ j ∈ t.2, ∃ x y, w=x++3::y ∧ acepta a x ∧ (motor b).corre 0 y=j := by
  induction w using desde_fin with
  | nil => exact ⟨rfl,by simp [Motor.corre]⟩
  | anexar l k ih =>
    dsimp only at ih ⊢
    rw [Motor.corre_append,Motor.corre_append]
    let q := (cadena a b).corre (0,[]) l
    change (extender a b q k).1=paso a ((motor a).corre 0 l) k ∧
      ∀ j ∈ (extender a b q k).2, _
    have eq : q.1=(motor a).corre 0 l := ih.1
    refine ⟨congrArg (fun i => paso a i k) eq,?_⟩
    intro j m
    have viejo (e : j ∈ (q.2.map fun s => paso b s k).eraseDups) :
        ∃ x y, l++[k]=x++3::y ∧ acepta a x ∧ (motor b).corre 0 y=j := by
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp e)
      obtain ⟨x,y,d,g,u⟩ := ih.2 i hi
      exact ⟨x,y++[k],by simp [d],g,by rw [Motor.corre_append,u];rfl⟩
    simp only [extender] at m
    split at m
    · next h =>
      rcases List.mem_cons.mp m with rfl|e
      · obtain ⟨rfl,ha⟩ := h
        rw [eq] at ha
        exact ⟨l,[],rfl,ha,rfl⟩
      exact viejo e
    exact viejo m

theorem concatenar_bien (h : concatenar a b=some c) (v : Valida w) (u : acepta c w) :
    ∃ x y, w=x++3::y ∧ acepta a x ∧ acepta b y := by
  rw [compilar_bien h v] at u
  obtain ⟨j,e,p⟩ := List.any_eq_true.mp u
  obtain ⟨x,y,g,f,rfl⟩ := (separador a b w).2 j e
  exact ⟨x,y,g,f,p⟩

end Particion592.Verificador
#print axioms Particion592.Verificador.inverso_bien
#print axioms Particion592.Verificador.concatenar_bien
