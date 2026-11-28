#include <algorithm>
#include <cstdlib>
#include <iostream>

int main(int argc, char** argv) {
    if (argc != 2) {
        return 1;
    }
    const int limit = std::atoi(argv[1]);
    if (limit < 2 || limit > 10000000) {
        return 1;
    }
    int screened = 0;
    int shortfalls = 0;
    int ties = 0;
    int decade = 1;
    int digits = 1;
    for (int q = 2; q <= limit; ++q) {
        if (q == 10 * decade) {
            decade *= 10;
            ++digits;
        }
        if (q % 2 == 0 || q % 5 == 0) {
            continue;
        }
        int extraZeros = 0;
        for (int scaled = 2 * decade; scaled < q; scaled *= 2) {
            ++extraZeros;
        }
        const int threshold = 9 * (digits - 1) + extraZeros;
        int longest = 0;
        for (int j = 1; j < q && longest <= threshold; ++j) {
            int remainder = j;
            int length = 0;
            while (length <= threshold && 10 * remainder < 9 * q) {
                remainder = 10 * remainder % q;
                ++length;
            }
            longest = std::max(longest, length);
        }
        ++screened;
        if (longest <= threshold) {
            std::cout << "q=" << q << " longest=" << longest << " threshold=" << threshold << std::endl;
            shortfalls += longest < threshold;
            ties += longest == threshold;
        }
    }
    std::cout << "q=2.." << limit << " coprime_to_10=" << screened
              << " shortfalls=" << shortfalls << " ties=" << ties << std::endl;
}
