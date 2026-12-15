import Std

/-!
# Alturas en las dos vistas de un vértice

Un paso físico tiene una altura y, para cada vista, un cierre opcional.
El valor 4 indica un cierre sin exigencia de altura. La altura física es
como máximo 3. Se conserva el máximo desde el último cierre de cada vista.
Este modelo se aplica por separado en A, B y C.
-/

namespace Particion592.Alturas

def techo : List Nat → Nat
  | [] => 0
  | a :: t => max a (techo t)

def cambios (r : Nat) : List Nat → Nat
  | [] => 0
  | a :: s => (if a ≥ r then 1 else 0) + cambios r s

theorem techo_unir (s t : List Nat) : techo (s ++ t) = max (techo s) (techo t) := by
  induction s with
  | nil => simp [techo]
  | cons a s ih => simp only [List.cons_append, techo, ih]; omega

theorem cambios_unir (r : Nat) (s t : List Nat) :
    cambios r (s ++ t) = cambios r s + cambios r t := by
  induction s with
  | nil => simp [cambios]
  | cons a s ih => simp only [List.cons_append, cambios, ih]; omega

theorem hay_cambio {r : Nat} (hr : 0 < r) (s : List Nat) :
    0 < cambios r s ↔ r ≤ techo s := by
  induction s with
  | nil => simp [cambios, techo]; omega
  | cons a s ih =>
    simp only [cambios, techo]
    split <;> omega

/-- Los índices de la ruta a una hoja son cambios 3, cambios 2, cambios 1
aplicados a la lista de alturas ya atravesadas. -/
def Separacion (s t : List Nat) (h : Nat) : Prop :=
  ∀ r : Nat, 0 < r → (cambios r s < cambios r (s ++ t) ↔ r ≤ h)

theorem ruta (s t : List Nat) : Separacion s t (techo t) := by
  intro r hr
  rw [cambios_unir, ← hay_cambio hr]
  omega

/-- Al consumir una marca real de altura x hay que haber alcanzado
exactamente x. Se vuelve al acumulador 0 al consumir cualquier marca. -/
inductive Lee : Nat → List Nat → List (Option Nat) → Nat → Prop where
  | fin (u : Nat) : Lee u [] [] u
  | sigue {u v a h p} : Lee (max u a) h p v → Lee u (a::h) (none::p) v
  | cierra {u v a h p x} : x = 4 ∨ max u a = x → Lee 0 h p v → Lee u (a::h) (some x::p) v

theorem Lee.pegar {u v w a b c d} (p : Lee u a b v) (q : Lee v c d w) :
    Lee u (a ++ c) (b ++ d) w := by
  induction p with
  | fin => exact q
  | sigue _ ih => exact .sigue (ih q)
  | cierra h _ ih => exact .cierra h (ih q)

theorem Lee.partir {u v a b c d} (p : Lee u (a ++ c) (b ++ d) v)
    (l : a.length = b.length) : ∃ z, Lee u a b z ∧ Lee z c d v := by
  induction a generalizing u b with
  | nil =>
    cases b with
    | nil => exact ⟨u, .fin _, p⟩
    | cons => simp at l
  | cons h t ih =>
    cases b with
    | nil => simp at l
    | cons y r =>
      simp only [List.length_cons,Nat.succ.injEq] at l
      simp only [List.cons_append] at p
      cases p with
      | sigue e =>
        obtain ⟨z,iz,der⟩ := ih e l
        exact ⟨z, .sigue iz, der⟩
      | cierra hx e =>
        obtain ⟨z,iz,der⟩ := ih e l
        exact ⟨z, .cierra hx iz, der⟩

def huecos (s : List Nat) : List (Option Nat) := s.map fun _ => none

theorem Lee.intervalo {u v : Nat} {m t : List Nat} {b y : Nat} {z : List (Option Nat)}
    (p : Lee u (m ++ b::t) (huecos m ++ some y::z) v) :
    y = 4 ∨ max u (techo (m ++ [b])) = y := by
  induction m generalizing u with
  | nil =>
    simp only [huecos,List.map_nil,List.nil_append] at p
    cases p with
    | cierra h _ => simpa [techo] using h
  | cons x m ih =>
    simp only [List.cons_append,huecos,List.map_cons] at p
    cases p with
    | sigue e =>
      have q := ih e
      simp only [List.cons_append,techo]
      omega

/-- Entre dos marcas consecutivas, la altura del ancestro común de
las rutas así numeradas coincide con la exigida por la segunda marca. -/
theorem Lee.entre_marcas {u v : Nat} {s m t : List Nat} {a b x y : Nat}
    {p z : List (Option Nat)}
    (e : Lee u (s ++ a::(m ++ b::t)) (p ++ some x::(huecos m ++ some y::z)) v)
    (l : s.length = p.length) (hy : y ≤ 3) : Separacion (s ++ [a]) (m ++ [b]) y := by
  obtain ⟨_,_,der⟩ := e.partir l
  cases der with
  | cierra _ r =>
    have ht := r.intervalo
    have h : techo (m ++ [b]) = y := by omega
    rw [← h]
    exact ruta _ _

def altura (q x : Nat) := min 3 (min x q)
def comunes (q : Nat) (s : List Nat) := s.map (altura q)

theorem techo_comun (q : Nat) (s : List Nat) :
    techo (comunes q s) = min 3 (min q (techo s)) := by
  induction s with
  | nil => simp [comunes,techo]
  | cons a s ih =>
    change max (altura q a) (techo (comunes q s)) = min 3 (min q (max a (techo s)))
    rw [ih]; unfold altura; omega

theorem acotada {s : List Nat} {q : Nat} (hq : 0 < q)
    (hs : ∀ x ∈ s, 0 < x) : ∀ z ∈ comunes q s, 1 ≤ z ∧ z ≤ 3 := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
  have := hs x hx
  unfold altura; omega

/-- En la primera lectura el valor ya acumulado es 0 o un apoyo que
se obtuvo en la fase precedente. Tras el primer cierre vale 0. -/
inductive Activa (p : Nat) : Nat → List Nat → Prop where
  | vacia : Activa p 0 []
  | letra {u x s} : x ≤ 4 → (x=4 ∨ u ≤ x) → (x=4 ∨ x ≤ p ∨ u=x) →
      Activa p 0 s → Activa p u (x::s)

theorem Activa.vale {p u q : Nat} {s : List Nat} (h : Activa p u s)
    (hp : p ≤ q) : Lee u (comunes q s) (s.map some) 0 := by
  induction h with
  | vacia => exact .fin _
  | @letra u x s h1 h2 h3 _ ih =>
    exact .cierra (by unfold altura; omega) ih

theorem sin_cierres (s : List Nat) (u : Nat) : Lee u s (huecos s) (max u (techo s)) := by
  induction s generalizing u with
  | nil => simp [huecos, techo]; exact .fin _
  | cons x s ih =>
    have e := ih (max u x)
    have k : max u (techo (x::s)) = max (max u x) (techo s) := by
      simp only [techo]; omega
    rw [k]
    exact .sigue e

structure Pasiva (p q : Nat) (s : List Nat) (debe : Bool) : Prop where
  umbral : p ≤ q
  real : q ≤ 4
  fija : debe = true → q = 4 ∨ p = q
  apoyo : debe = true → p < 4 → p ≤ techo s

theorem Pasiva.apoyada {p q : Nat} {s : List Nat} {g : Bool}
    (r : Pasiva p q s g) :
    techo (comunes q s) ≤ q ∧ (g = true → q = 4 ∨ techo (comunes q s) = q) := by
  rw [techo_comun]
  refine ⟨by omega, ?_⟩
  intro h
  have := r.real
  have hf := r.fija h
  have ha := r.apoyo h
  omega

/-- Si el actor no da la doble, al final de la fase se puede transmitir
el apoyo a la fase que sigue. -/
theorem transmite {p q u : Nat} {s : List Nat} {g : Bool}
    (a : Activa p u s) (r : Pasiva p q s g) :
    ∃ v : Nat, Lee u (comunes q s) (s.map some) 0 ∧
      Lee 0 (comunes q s) (huecos (comunes q s)) v ∧ v ≤ q ∧
      (g = true → q = 4 ∨ v = q) := by
  refine ⟨techo (comunes q s),a.vale r.umbral,?_,r.apoyada⟩
  simpa using sin_cierres (comunes q s) 0

/-- Si el actor da la doble, su último paso cierra ambas vistas. -/
theorem doble {p q u x : Nat} {s : List Nat}
    (a : Activa p u (s ++ [x])) (r : Pasiva p q (s ++ [x]) true) :
    Lee u (comunes q (s ++ [x])) ((s ++ [x]).map some) 0 ∧
    Lee 0 (comunes q (s ++ [x])) (huecos (comunes q s) ++ [some q]) 0 := by
  refine ⟨a.vale r.umbral,?_⟩
  have h := r.apoyada.2 rfl
  have e : comunes q (s ++ [x]) = comunes q s ++ [altura q x] := by
    simp [comunes]
  rw [e,techo_unir] at h
  simp only [techo,Nat.max_zero] at h
  rw [e]
  have previo : Lee 0 (comunes q s) (huecos (comunes q s)) (techo (comunes q s)) := by
    simpa using sin_cierres (comunes q s) 0
  exact previo.pegar (.cierra h (.fin 0))


theorem desde_cero {s : List Nat} {p : Nat}
    (h : ∀ x ∈ s, x ≤ 4 ∧ (x = 4 ∨ x ≤ p)) : Activa p 0 s := by
  induction s with
  | nil => exact .vacia
  | cons x t ih =>
    obtain ⟨h1,h2⟩ := h x (by simp)
    exact .letra h1 (Or.inr (Nat.zero_le _)) (by omega)
      (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- En una fase posterior, 'g' es la bandera transmitida, 'u' el máximo
ya obtenido, 'x' la primera altura y 'p' la nueva cota. -/
theorem desde_bandera {x u p : Nat} {g : Bool} {s : List Nat}
    (h : x ≤ 4) (k : u ≤ x) (apoyo : g = true → x = 4 ∨ u = x)
    (prueba : x = 4 ∨ x ≤ p ∨ g = true)
    (resto : ∀ y ∈ s, y ≤ 4 ∧ (y = 4 ∨ y ≤ p)) :
    Activa p u (x::s) := by
  apply Activa.letra h (Or.inr k) _ (desde_cero resto)
  rcases prueba with a | b | c
  · exact Or.inl a
  · exact Or.inr (Or.inl b)
  · exact (apoyo c).imp_right Or.inr

theorem huecos_comunes (p : Nat) (s : List Nat) : huecos (comunes p s) = huecos s := by
  simp [huecos, comunes, List.map_map, Function.comp_def]

/-- Especificación de las fases en un vértice. Se pueden intercambiar las dos
vistas. Al transmitir una bandera, la vista pasiva será la siguiente activa.
Se permite que el valor reservado no se cierre si ya no quedan marcas. -/
inductive Calendario : Nat → Nat → List (Option Nat) → List (Option Nat) → Prop where
  | fin (u v : Nat) : Calendario u v [] []
  | invertir {u v i d} : Calendario u v i d → Calendario v u d i
  | dos {u p q x s i d} :
      0 < q → (∀ y ∈ s ++ [x], 0 < y) →
      Activa p u (s ++ [x]) → Pasiva p q (s ++ [x]) true →
      Calendario 0 0 i d →
      Calendario u 0 (((s ++ [x]).map some) ++ i) ((huecos s ++ [some q]) ++ d)
  | pasar {u p q s i d g} :
      0 < q → (∀ y ∈ s, 0 < y) → Activa p u s → Pasiva p q s g →
      (∀ v : Nat, v ≤ q → (g = true → q = 4 ∨ v = q) → Calendario v 0 d i) →
      Calendario u 0 (s.map some ++ i) (huecos s ++ d)

def Acotadas (h : List Nat) : Prop := ∀ z ∈ h, 1 ≤ z ∧ z ≤ 3

theorem Acotadas.pegar {s t : List Nat} (a : Acotadas s) (b : Acotadas t) :
    Acotadas (s ++ t) := by
  intro z hz
  exact (List.mem_append.mp hz).elim (a z) (b z)

theorem Calendario.realizar {u v i d} (c : Calendario u v i d) :
    ∃ h a b, Acotadas h ∧ Lee u h i a ∧ Lee v h d b := by
  induction c with
  | fin u v => exact ⟨[],u,v,by simp [Acotadas],.fin _,.fin _⟩
  | invertir _ ih =>
    obtain ⟨h,a,b,h1,h2,h3⟩ := ih
    exact ⟨h,b,a,h1,h3,h2⟩
  | dos hq hs ac pa _ ih =>
    obtain ⟨h,a,b,h1,h2,h3⟩ := ih
    obtain ⟨iz,der⟩ := doble ac pa
    rw [huecos_comunes] at der
    exact ⟨_,a,b,Acotadas.pegar (acotada hq hs) h1,iz.pegar h2,der.pegar h3⟩
  | pasar hq hs ac pa _ ih =>
    obtain ⟨v,iz,der,le,apoyo⟩ := transmite ac pa
    obtain ⟨h,a,b,h1,h2,h3⟩ := ih v le apoyo
    rw [huecos_comunes] at der
    exact ⟨_,b,a,Acotadas.pegar (acotada hq hs) h1,iz.pegar h3,der.pegar h2⟩

def Recupera (h : List Nat) (etiquetas : List (Option Nat)) : Prop :=
  h.length = etiquetas.length ∧
  ∀ (s m t : List Nat) (a b x y : Nat) (p z : List (Option Nat)),
    h = s ++ a::(m ++ b::t) → etiquetas = p ++ some x::(huecos m ++ some y::z) →
    s.length = p.length → y ≤ 3 → Separacion (s ++ [a]) (m ++ [b]) y

theorem Lee.recupera {u v h e} (r : Lee u h e v) : Recupera h e := by
  constructor
  · induction r with
    | fin => rfl
    | sigue _ ih => exact congrArg Nat.succ ih
    | cierra _ _ ih => exact congrArg Nat.succ ih
  · intro s m t a b x y p z hs he l hy
    rw [hs,he] at r
    exact r.entre_marcas l hy

/-- Una sola lista de alturas físicas da las dos selecciones solicitadas. -/
theorem Calendario.compatible {i d} (c : Calendario 0 0 i d) :
    ∃ h, Acotadas h ∧ Recupera h i ∧ Recupera h d := by
  obtain ⟨h,_,_,hh,hi,hd⟩ := c.realizar
  exact ⟨h,hh,hi.recupera,hd.recupera⟩

#print axioms Calendario.compatible
#print axioms desde_bandera

#print axioms Lee.entre_marcas
#print axioms transmite
#print axioms doble

end Particion592.Alturas
