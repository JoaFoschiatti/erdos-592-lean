import LocCaso16
import CargarProdK
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso16
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def pg4extra : Nat := tomaNumero% "datos/P16-4.extra"
noncomputable def pg4M : Mundo := presenta baseL 4 pg4extra

private noncomputable def pg4G : Grupo := tomaGrupo% "datos/P16-4.serie"
private theorem pg4Gf0 : pg4G.t.bien pg4M.n pg4M.w := by decide +kernel
private theorem pg4Gf1 : buscar pg4M pg4G.b pg4G.mascara pg4G.t.a pg4G.d.a pg4G.a := by decide +kernel
private theorem pg4Gf2 : buscar pg4M pg4G.b pg4G.mascara pg4G.t.b pg4G.d.b pg4G.l := by decide +kernel
private theorem pg4Gf3 : buscar pg4M pg4G.b pg4G.mascara pg4G.t.c pg4G.d.c pg4G.c := by decide +kernel
private theorem pg4Gf4 : enlaza pg4M pg4G.t pg4G.d 1 pg4G.u := by decide +kernel
private theorem pg4Gf5 : enlaza pg4M pg4G.t pg4G.d 2 pg4G.v := by decide +kernel
private theorem pg4Gf6 : enlaza pg4M pg4G.t pg4G.d 3 pg4G.w := by decide +kernel
private theorem reglaspg4G : Reglas pg4M pg4G :=
  ⟨pg4Gf0,pg4Gf1,pg4Gf2,pg4Gf3,pg4Gf4,pg4Gf5,pg4Gf6⟩

private noncomputable def pg4F : Placa := tomaPlaca% "datos/P16-4.placa"
private theorem pg4Ff0 : pg4F.normal := by decide +kernel
private theorem pg4Ff1 : sinLetras pg4F.n pg4F.nodos := by decide +kernel
private theorem pg4Ff2 : pg4F.giros := by decide +kernel
private theorem pg4Ff3 : seguidas pg4F.m pg4F.nodos pg4F.cola pg4F.reforzar := by decide +kernel
private theorem pg4Ff4 : presenteEn pg4F.n pg4F.nodos pg4F.pago pg4F.acierto := by decide +kernel
private theorem pg4Ff5 : presenteEn pg4F.n pg4F.nodos pg4F.falta pg4F.fallo := by decide +kernel
private theorem pg4Ff6 : buscar pg4M pg4G.b pg4G.mascara pg4F.idiomas pg4F.destinos pg4F.busqueda := by decide +kernel
private theorem pg4Ff7 : saltos pg4M pg4F.n pg4F.nodos pg4F.falta pg4F.idiomas pg4F.destinos := by decide +kernel
private theorem pg4Ff8 : bordes pg4M.n pg4F.n pg4G.t pg4F.nodos pg4F.pago pg4F.cola := by decide +kernel
private theorem pg4Ff9 : pg4F.publica := by decide +kernel
private theorem listapg4F : Lista pg4M pg4G pg4F :=
  ⟨pg4Ff0,pg4Ff1,pg4Ff2,pg4Ff3,pg4Ff4,pg4Ff5,pg4Ff6,pg4Ff7,pg4Ff8,pg4Ff9⟩

private noncomputable def pg4T : TablaProducto := tomaProducto% "datos/P16-4.prod"
private theorem pg4Tf0 : pg4M.w=28 := by decide +kernel
private theorem pg4Tf1 : acaba pg4M.n pg4T.t := by decide +kernel
private theorem pg4Tf2 : registro pg4M.m pg4T.inicio.cant pg4T.t pg4T.inicio.datos := by decide +kernel
private theorem pg4Tf3 : indica pg4M.m pg4T.lista pg4T.inicio.control := by decide +kernel
private theorem pg4Tf4 : carga pg4M.m pg4T.lista pg4T.t pg4T.v pg4T.completar := by decide +kernel
private theorem pg4Tf5 : buscar pg4M pg4T.b pg4T.mascara pg4T.t.a pg4T.d.x pg4T.da := by decide +kernel
private theorem pg4Tf6 : buscar pg4M pg4T.b pg4T.mascara pg4T.t.b pg4T.d.y pg4T.db := by decide +kernel
private theorem pg4Tf7 : enLetra pg4M pg4T.t pg4T.d 1 pg4T.uno := by decide +kernel
private theorem pg4Tf8 : enLetra pg4M pg4T.t pg4T.d 2 pg4T.dos := by decide +kernel
private theorem pg4Tf9 : enLetra pg4M pg4T.t pg4T.d 3 pg4T.tres := by decide +kernel
private theorem pg4Tf10 : porTres pg4M pg4T.t pg4T.v pg4T.d pg4T.separador := by decide +kernel
private theorem prodpg4T : Probada pg4M pg4T :=
  ⟨pg4Tf0,pg4Tf1,pg4Tf2,pg4Tf3,pg4Tf4,pg4Tf5,pg4Tf6,pg4Tf7,pg4Tf8,pg4Tf9,pg4Tf10⟩

private noncomputable def pg4Y0 : Coleccion Testigo := tomaTestigos% "datos/P16-4-0.ped"
private theorem okpg4Y0 : pg4Y0.todas
    (Testigo.ver columnas pg4F.carta pg4T.inicio sinGiros) := by decide +kernel

private noncomputable def pg4Y1 : Coleccion Testigo := tomaTestigos% "datos/P16-4-1.ped"
private theorem okpg4Y1 : pg4Y1.todas
    (Testigo.ver columnas pg4F.carta pg4T.inicio sinGiros) := by decide +kernel

private noncomputable def pg4Y2 : Coleccion Testigo := tomaTestigos% "datos/P16-4-2.ped"
private theorem okpg4Y2 : pg4Y2.todas
    (Testigo.ver columnas pg4F.carta pg4T.inicio sinGiros) := by decide +kernel

noncomputable def pg4Banco : Banco := (Coleccion.rama (bancoP pg4Y0) (Coleccion.rama (bancoP pg4Y1) (bancoP pg4Y2)))

theorem pg4Verificado {A : Mundo} (z : Muerto A) (h : Coinciden pg4M A 4) :
    Acredita (Excepcion A columnas) pg4Banco := by
  have a := listapg4F.menu reglaspg4G (M:=A) h
  have u := prodpg4T.correcta (M:=A) h z
  exact (acreditar (aceptaP z a u (no_gira _) okpg4Y0) (acreditar (aceptaP z a u (no_gira _) okpg4Y1) (aceptaP z a u (no_gira _) okpg4Y2)))

#print axioms pg4Verificado

end Particion592.Nucleo.Caso16
