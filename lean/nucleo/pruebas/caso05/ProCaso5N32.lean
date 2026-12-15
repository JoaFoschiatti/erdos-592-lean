import LocCaso5
import CargarProdK
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso5
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def pg32extra : Nat := tomaNumero% "datos/P5-32.extra"
noncomputable def pg32M : Mundo := presenta baseL 32 pg32extra

private noncomputable def pg32G : Grupo := tomaGrupo% "datos/P5-32.serie"
private theorem pg32Gf0 : pg32G.t.bien pg32M.n pg32M.w := by decide +kernel
private theorem pg32Gf1 : buscar pg32M pg32G.b pg32G.mascara pg32G.t.a pg32G.d.a pg32G.a := by decide +kernel
private theorem pg32Gf2 : buscar pg32M pg32G.b pg32G.mascara pg32G.t.b pg32G.d.b pg32G.l := by decide +kernel
private theorem pg32Gf3 : buscar pg32M pg32G.b pg32G.mascara pg32G.t.c pg32G.d.c pg32G.c := by decide +kernel
private theorem pg32Gf4 : enlaza pg32M pg32G.t pg32G.d 1 pg32G.u := by decide +kernel
private theorem pg32Gf5 : enlaza pg32M pg32G.t pg32G.d 2 pg32G.v := by decide +kernel
private theorem pg32Gf6 : enlaza pg32M pg32G.t pg32G.d 3 pg32G.w := by decide +kernel
private theorem reglaspg32G : Reglas pg32M pg32G :=
  ⟨pg32Gf0,pg32Gf1,pg32Gf2,pg32Gf3,pg32Gf4,pg32Gf5,pg32Gf6⟩

private noncomputable def pg32F : Placa := tomaPlaca% "datos/P5-32.placa"
private theorem pg32Ff0 : pg32F.normal := by decide +kernel
private theorem pg32Ff1 : sinLetras pg32F.n pg32F.nodos := by decide +kernel
private theorem pg32Ff2 : pg32F.giros := by decide +kernel
private theorem pg32Ff3 : seguidas pg32F.m pg32F.nodos pg32F.cola pg32F.reforzar := by decide +kernel
private theorem pg32Ff4 : presenteEn pg32F.n pg32F.nodos pg32F.pago pg32F.acierto := by decide +kernel
private theorem pg32Ff5 : presenteEn pg32F.n pg32F.nodos pg32F.falta pg32F.fallo := by decide +kernel
private theorem pg32Ff6 : buscar pg32M pg32G.b pg32G.mascara pg32F.idiomas pg32F.destinos pg32F.busqueda := by decide +kernel
private theorem pg32Ff7 : saltos pg32M pg32F.n pg32F.nodos pg32F.falta pg32F.idiomas pg32F.destinos := by decide +kernel
private theorem pg32Ff8 : bordes pg32M.n pg32F.n pg32G.t pg32F.nodos pg32F.pago pg32F.cola := by decide +kernel
private theorem pg32Ff9 : pg32F.publica := by decide +kernel
private theorem listapg32F : Lista pg32M pg32G pg32F :=
  ⟨pg32Ff0,pg32Ff1,pg32Ff2,pg32Ff3,pg32Ff4,pg32Ff5,pg32Ff6,pg32Ff7,pg32Ff8,pg32Ff9⟩

private noncomputable def pg32T : TablaProducto := tomaProducto% "datos/P5-32.prod"
private theorem pg32Tf0 : pg32M.w=28 := by decide +kernel
private theorem pg32Tf1 : acaba pg32M.n pg32T.t := by decide +kernel
private theorem pg32Tf2 : registro pg32M.m pg32T.inicio.cant pg32T.t pg32T.inicio.datos := by decide +kernel
private theorem pg32Tf3 : indica pg32M.m pg32T.lista pg32T.inicio.control := by decide +kernel
private theorem pg32Tf4 : carga pg32M.m pg32T.lista pg32T.t pg32T.v pg32T.completar := by decide +kernel
private theorem pg32Tf5 : buscar pg32M pg32T.b pg32T.mascara pg32T.t.a pg32T.d.x pg32T.da := by decide +kernel
private theorem pg32Tf6 : buscar pg32M pg32T.b pg32T.mascara pg32T.t.b pg32T.d.y pg32T.db := by decide +kernel
private theorem pg32Tf7 : enLetra pg32M pg32T.t pg32T.d 1 pg32T.uno := by decide +kernel
private theorem pg32Tf8 : enLetra pg32M pg32T.t pg32T.d 2 pg32T.dos := by decide +kernel
private theorem pg32Tf9 : enLetra pg32M pg32T.t pg32T.d 3 pg32T.tres := by decide +kernel
private theorem pg32Tf10 : porTres pg32M pg32T.t pg32T.v pg32T.d pg32T.separador := by decide +kernel
private theorem prodpg32T : Probada pg32M pg32T :=
  ⟨pg32Tf0,pg32Tf1,pg32Tf2,pg32Tf3,pg32Tf4,pg32Tf5,pg32Tf6,pg32Tf7,pg32Tf8,pg32Tf9,pg32Tf10⟩

private noncomputable def pg32Y0 : Coleccion Testigo := tomaTestigos% "datos/P5-32-0.ped"
private theorem okpg32Y0 : pg32Y0.todas
    (Testigo.ver columnas pg32F.carta pg32T.inicio sinGiros) := by decide +kernel

private noncomputable def pg32Y1 : Coleccion Testigo := tomaTestigos% "datos/P5-32-1.ped"
private theorem okpg32Y1 : pg32Y1.todas
    (Testigo.ver columnas pg32F.carta pg32T.inicio sinGiros) := by decide +kernel

private noncomputable def pg32Y2 : Coleccion Testigo := tomaTestigos% "datos/P5-32-2.ped"
private theorem okpg32Y2 : pg32Y2.todas
    (Testigo.ver columnas pg32F.carta pg32T.inicio sinGiros) := by decide +kernel

private noncomputable def pg32Y3 : Coleccion Testigo := tomaTestigos% "datos/P5-32-3.ped"
private theorem okpg32Y3 : pg32Y3.todas
    (Testigo.ver columnas pg32F.carta pg32T.inicio sinGiros) := by decide +kernel

noncomputable def pg32Banco : Banco := (Coleccion.rama (Coleccion.rama (bancoP pg32Y0) (bancoP pg32Y1)) (Coleccion.rama (bancoP pg32Y2) (bancoP pg32Y3)))

theorem pg32Verificado {A : Mundo} (z : Muerto A) (h : Coinciden pg32M A 32) :
    Acredita (Excepcion A columnas) pg32Banco := by
  have a := listapg32F.menu reglaspg32G (M:=A) h
  have u := prodpg32T.correcta (M:=A) h z
  exact (acreditar (acreditar (aceptaP z a u (no_gira _) okpg32Y0) (aceptaP z a u (no_gira _) okpg32Y1)) (acreditar (aceptaP z a u (no_gira _) okpg32Y2) (aceptaP z a u (no_gira _) okpg32Y3)))

#print axioms pg32Verificado

end Particion592.Nucleo.Caso5
