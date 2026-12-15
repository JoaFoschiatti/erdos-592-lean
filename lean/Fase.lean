import LecturaFisica

/-!
# Prueba simultánea de las obligaciones de altura de una fase

Los símbolos de valor 4 son libres. En el registro de una fase se incluye
la marca doble final. La cota de un actor se puede usar incluso cuando
es estrictamente menor que la separación que queda pendiente.
-/

namespace Particion592.Reflejo
abbrev Cota := Actor → Nat

def pone (p : Cota) (a : Accion) : Accion := (a.1,min 3 (min (p a.1) a.2))

def fisica (p : Cota) (z : Diario) := z.map (pone p)
def voz (a : Actor) (z : Diario) := z.filter fun y => decide (y.1=a)

def pico : Diario → Nat
  | [] => 0
  | z::s => max z.2 (pico s)

def Rango (l : Diario) : Prop := ∀ a ∈ l, 1 ≤ a.2 ∧ a.2 ≤ 3

def De (x : Actor) (l : Diario) : Prop := ∀ a ∈ l, a.1=x ∧ 0<a.2

def recibe (g : Bool) (u : Nat) : Diario → Prop
  | [] => u=0
  | a::_ => a.2=4 ∨ (u ≤ a.2 ∧ (g=true → u=a.2))

inductive Activas (p : Cota) : Bool → Diario → Prop where
  | nada : Activas p false []
  | paso {x : Actor} {h : Nat} {g : Bool} {z : Diario} :
      0<h → h≤4 → (h=4 ∨ h≤p x ∨ g=true) → Activas p false z →
      Activas p g ((x,h)::z)

def alcanza (p : Cota) (x : Actor) (z : Diario) : Prop :=
  p x = 4 ∨ ∃ k, (x,k) ∈ z ∧ p x ≤ k

/-- d emite la doble. o es el otro actor. q y r son los valores
en las dos lecturas pasivas. g es la bandera recibida y g' la emitida. -/
structure Fase (p : Cota) (d o : Actor) (q r : Nat) (g g' : Bool) (z : Diario) : Prop where
  topes : ∀ x, 1 ≤ p x ∧ p x ≤ 4
  activas : Activas p g z
  pasivo : q=4 ∨ q=p d
  pendiente : p o ≤ r
  exacto : g'=true → r=4 ∨ r=p o
  llega : alcanza p d z
  da : g'=true → alcanza p o z

variable {a b c d x y : Actor} {p : Cota}
variable {z l s t m : Diario} {q r u v : Nat} {g g' : Bool}

theorem Activas.rango (h : Activas p g z) (t : ∀ a, 1≤p a) : Rango (fisica p z) := by
  intro x hx
  induction h with
  | nada => simp [fisica] at hx
  | @paso a k e l hpos _ _ _ ih =>
    simp only [fisica,List.map_cons,List.mem_cons] at hx
    rcases hx with rfl|h
    · change 1 ≤ min 3 (min (p a) k) ∧ min 3 (min (p a) k) ≤ 3
      have := t a
      omega
    exact ih h

theorem Activas.lee (h : Activas p g z) (r : recibe g u z) (t : LeePar 0 l s) :
    LeePar u (fisica p z ++ l) (z ++ s) := by
  induction h generalizing u with
  | nada =>
    have h : u=0 := r
    subst u
    exact t
  | @paso x k e l pos le dis _ ih =>
    apply LeePar.cierra
    · change k=4 ∨ max u (min 3 (min (p x) k))=k
      change k=4 ∨ u≤k ∧ (e=true → u=k) at r
      cases e <;> simp at dis r <;> omega
    apply ih
    cases l with
    | nil => rfl
    | cons a l => exact .inr ⟨Nat.zero_le _,fun h => by contradiction⟩

theorem voz_de (x : Actor) (h : Rango z) : De x (voz x z) := by
  intro y hy
  obtain ⟨mem,eq⟩ := List.mem_filter.mp hy
  exact ⟨of_decide_eq_true eq,(h y mem).1⟩

theorem acota_pico (h : ∀ a ∈ z, a.2 ≤ q) : pico z ≤ q := by
  induction z with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    rw [pico]
    exact Nat.max_le.mpr ⟨h _ List.mem_cons_self,ih fun y hy => h _ (List.mem_cons_of_mem a hy)⟩

theorem en_pico {a : Accion} (h : a ∈ z) : a.2 ≤ pico z := by
  induction z with
  | nil => simp at h
  | cons b z ih =>
    rw [pico]
    rcases List.mem_cons.mp h with rfl|g
    · exact Nat.le_max_left _ _
    exact Nat.le_trans (ih g) (Nat.le_max_right _ _)

theorem cota_voz (p : Cota) (x : Actor) (z : Diario) :
    pico (voz x (fisica p z)) ≤ p x := by
  apply acota_pico
  intro y hy
  obtain ⟨mem,eq⟩ := List.mem_filter.mp hy
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp mem
  have e : a.1=x := of_decide_eq_true eq
  change min 3 (min (p a.1) a.2) ≤ p x
  rw [e]
  omega

theorem maxima_voz (h : alcanza p x z) (k : p x ≤ 4) :
    p x=4 ∨ pico (voz x (fisica p z)) = p x := by
  rcases h with h|⟨a,ha,le⟩
  · exact .inl h
  have t : pone p (x,a) ∈ voz x (fisica p z) :=
    List.mem_filter.mpr ⟨List.mem_map.mpr ⟨(x,a),ha,rfl⟩,by simp [pone]⟩
  have g := en_pico t
  change min 3 (min (p x) a) ≤ _ at g
  have := cota_voz p x z
  omega

theorem Fase.entrega (h : Fase p d x q r g g' z) (t : Diario) :
    recibe g' (pico (voz x (fisica p z))) ((x,r)::t) := by
  change r=4 ∨ _ ≤ r ∧ (g'=true → _=r)
  by_cases libre : r=4
  · exact .inl libre
  refine .inr ⟨Nat.le_trans (cota_voz p x z) h.pendiente,?_⟩
  intro e
  have u := (h.exacto e).resolve_left libre
  rw [u]
  exact (maxima_voz (h.da e) (h.topes x).2).resolve_left (fun w => libre (u.trans w))

theorem Fase.debe (h : Fase p d x q r g g' z) :
    q=4 ∨ pico (voz d (fisica p z))=q := by
  rcases h.pasivo with t|t
  · exact .inl t
  rw [t]
  exact maxima_voz h.llega (h.topes d).2

theorem LeePar.pendiente (h : De x z)
    (cola : LeePar (max u (pico z)) l ((x,q)::s)) :
    LeePar u (z++l) ((x,q)::s) := by
  induction z generalizing u with
  | nil => simpa [pico] using cola
  | cons a z ih =>
    obtain ⟨b,k⟩ := a
    obtain ⟨eq,gt⟩ := h (b,k) List.mem_cons_self
    change b=x at eq
    subst b
    apply LeePar.sigue gt
    apply ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simpa [pico,Nat.max_assoc] using cola

theorem LeePar.consumir (h : De x z) (n : z ≠ [])
    (logra : q=4 ∨ max u (pico z) = q) (cola : LeePar 0 l s) :
    LeePar u (z++l) ((x,q)::s) := by
  induction z generalizing u with
  | nil => contradiction
  | cons a z ih =>
    obtain ⟨b,k⟩ := a
    obtain ⟨eq,gt⟩ := h (b,k) List.mem_cons_self
    change b=x at eq
    subst b
    by_cases e : z=[]
    · subst z
      exact .cierra (by simpa [pico] using logra) cola
    apply LeePar.sigue gt
    apply ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) e
    simpa [pico,Nat.max_assoc] using logra

end Particion592.Reflejo
#print axioms Particion592.Reflejo.Activas.lee
#print axioms Particion592.Reflejo.Fase.entrega
