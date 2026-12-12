/-
`CppStd.Containers10`: unit containers-10 of the C++ working draft
(`containers.tex`, lines 20514-22933): contiguous access (`std::span`,
[views.contiguous], [span.syn], [views.span]) and multidimensional access
(`std::extents`, the layout mapping requirements and the `layout_left` and
`layout_right` policies, [views.multidim], [mdspan.overview], [mdspan.syn],
[mdspan.extents], [mdspan.layout]).

Modules:
- `Containers10.Basic`: shared vocabulary (extent arithmetic, index types,
  the index space, the memory model, the language oracle).
- `Containers10.Span`: `std::span` ([span.cons], [span.deduct], [span.sub],
  [span.obs], [span.elem], [span.iterators], [span.objectrep]).
- `Containers10.Extents`: `std::extents` ([mdspan.extents.overview],
  [mdspan.extents.expo], [mdspan.extents.cons], [mdspan.extents.obs],
  [mdspan.extents.cmp]).
- `Containers10.LayoutGeneral`: layout mapping requirements and mixed-radix
  arithmetic ([mdspan.layout.general], [mdspan.layout.reqmts],
  [mdspan.layout.policy.reqmts], [mdspan.layout.policy.overview]).
- `Containers10.LayoutLeftRight`: `layout_left::mapping` and
  `layout_right::mapping` ([mdspan.layout.left], [mdspan.layout.right]).
- `Containers10.Mdspan`: `dextents`, `dims` and the policy requirement proofs.
- `Containers10.SpanCons`: the `constexpr`/`noexcept`/`explicit` properties of the
  span constructors ([span.cons]).
- `Containers10.SpanIter`: a concrete `span::iterator` ([span.iterators]).
- `Containers10.LayoutReqmts`: copy/move/swap/equality operations, the
  `< numeric_limits<index_type>::max()` bound and the affine form of strided
  mappings ([mdspan.layout.reqmts]).
- `Containers10.LayoutCons`: the `layout_stride` and padded-mapping constructors of
  `layout_left::mapping` and `layout_right::mapping` ([mdspan.layout.left.cons],
  [mdspan.layout.right.cons]).
-/
import CppStd.U.Containers10.Basic
import CppStd.U.Containers10.Span
import CppStd.U.Containers10.Extents
import CppStd.U.Containers10.LayoutGeneral
import CppStd.U.Containers10.LayoutLeftRight
import CppStd.U.Containers10.Mdspan
import CppStd.U.Containers10.SpanCons
import CppStd.U.Containers10.SpanIter
import CppStd.U.Containers10.LayoutReqmts
import CppStd.U.Containers10.LayoutCons
